"""A pair of different half-foams. Construct by incidence alone, then audit cells.

No coloring input. The six independent equations can be read off directly;
the search below is just a way to reproduce the chosen rotation. The second
check reconstructs the facets, issues fresh names and evaluates the rational
function on the glued complex without using those equations.
"""
from __future__ import annotations
from collections import Counter,defaultdict
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path
import json

from foam import DODECA,faces,forms,reductions,check,indices
from check_foam import cells,admissible,PAIRS,poly

MOVIE=(
    ("zip",0,11,9,1,10),
    ("tri",1,22,20,2,12,28),
    ("tri",9,27,29,8,19,21),
    ("zip",3,4,13,14,2),
    ("tri",4,25,23,5,15,21),
    ("tri",27,5,21,17,25,8),
    ("tri",6,8,17,16,5,7),
    ("zip",2,22,22,28,24),
    ("zip",24,26,26,18,16),
    ("zip",16,8,8,7,7),
)
ROTATION=(10,28,26,16,5,15,23,21,11,0,9,20,18,24,6,4,25,13,29,1,8,22,7,14,17,3,27,2,19,12)
OUTPUT=Path(__file__).parent/'checks'/'graft.json'


def rotations(net):
    """Propagate one chosen directed port. Keep cyclic order throughout."""
    at=defaultdict(list)
    for i,t in enumerate(net):
        for e in t:
            at[e].append(i)
    for i,t in enumerate(net):
        for f in t:
            todo=[(0,net[0][0],i,f)]
            image,vertices={},{}
            valid=True
            for a,b,c,d in todo:
                if a in vertices:
                    if vertices[a]!=c or image.get(b)!=d:
                        valid=False
                        break
                    continue
                vertices[a]=c
                for j in range(3):
                    x=net[a][(net[a].index(b)+j)%3]
                    y=net[c][(net[c].index(d)+j)%3]
                    if x in image and image[x]!=y:
                        valid=False
                        break
                    image[x]=y
                    todo.append((sum(at[x])-a,x,sum(at[y])-c,y))
            if valid and len(vertices)==len(net) and len(set(image.values()))==len(at):
                yield tuple(image[i] for i in range(len(at)))


def rref(rows,n):
    """Distinct pivots. Rows are binary equations on n free F4 quantities."""
    piv={}
    for a in rows:
        for k,z in sorted(piv.items(),reverse=True):
            if a>>k&1:
                a^=z
        if not a:
            continue
        k=a.bit_length()-1
        check(k<n,'bad column')
        for i,b in list(piv.items()):
            if b>>k&1:
                piv[i]^=a
        piv[k]=a
    free=sorted(set(range(n))-set(piv))
    def express(a):
        for k,z in piv.items():
            if a>>k&1:
                a^=z
        return sum(1<<j for j,k in enumerate(free) if a>>k&1)
    return free,express


def choose():
    g=DODECA
    for step in MOVIE:
        g=dict(reductions(g))[step]
    check(not g,'movie not finished')
    cups,rows,labels=forms(MOVIE)
    check(cups==[8,7,26,22] and rows==[3,7,15,14,10],'unexpected movie')
    for r in rotations(DODECA):
        equations=[labels[i]^(labels[r[i]]<<4) for i in range(30)]
        free,project=rref(equations,8)
        if len(free)!=2:
            continue
        read=[project(labels[i]) for i in range(30)]
        if 0 in read:
            continue
        check(r==ROTATION,'different valid rotation')
        witness=[4,10,26,15,19,2]
        smaller,again=rref([equations[i] for i in witness],8)
        check(smaller==free and all(again(a)==0 for a in equations),'not implied by six')
        seeds=[again(1<<k) for k in range(8)]
        check(seeds==[1,2,1,1,3,1,3,3],'wrong disk laws')
        check(all({read[x] for x in t}=={1,2,3} for t in DODECA),'bad ports')
        return dict(rotation=r,independent_edges=witness,pivots=6,free=free,seed_masks=seeds,
                    boundary_masks=read)
    raise ValueError('no compatible rotation')


@dataclass
class Side:
    count:int
    edge:dict
    constraints:list
    tetra:int
    arcs:int


@dataclass
class Piece:
    net:tuple
    sides:tuple
    dots:tuple


def block():
    disks,_,con,t,a,edge=cells(DODECA,MOVIE)
    def rotated(r):
        return Side(len(disks),{i:edge[r[i]] for i in range(30)},con,t,a)
    return Piece(DODECA,(rotated(range(30)),rotated(ROTATION)),())


def merged(side,other,relabel,connections,vertex):
    # Every glued interval is a boundary interval on each of two disks.
    # A vertex pairs three disks. An edge pairs one.
    change={other.edge[j]:side.edge[i] for i,j in connections}
    k=len(connections)
    check(len(change)==len(set(change.values()))==k,'seam disks must be distinct')
    total=side.count
    for i in range(other.count):
        if i not in change:
            change[i]=total
            total+=1
    m=dict(side.edge)
    for i,f in other.edge.items():
        check(m.get(relabel[i],change[f])==change[f],'two assignments on one edge')
        m[relabel[i]]=change[f]
    check(set(m.values())==set(range(total)),'hidden disk')
    con=side.constraints+[tuple(change[x] for x in q) for q in other.constraints]
    return Side(total,m,con,side.tetra+other.tetra,side.arcs+other.arcs-int(vertex))


def insert(piece,which,vertex=True,slot=0):
    """Vertex splice at index which, or edge splice at edge name which."""
    net=piece.net
    k=block()
    start=max(piece.sides[0].edge)+1
    cast={i:start+i for i in range(30)}
    dots=piece.dots
    if vertex:
        i,j=which,slot
        x,y,z=k.net[j]
        gluing=list(zip(net[i],(x,z,y)))
        for a,b in gluing:
            cast[b]=a
        out=net[:i]+net[i+1:]+tuple(tuple(cast[e] for e in t) for h,t in enumerate(k.net) if h!=j)
    else:
        a,b=which,slot
        gluing=[(a,b)]
        i=next(j for j,t in enumerate(net) if a in t)
        j=next(j for j,t in enumerate(k.net) if b in t)
        # Cross the two cut edges, preserving cyclic orders.
        left=tuple(tuple(cast[b] if e==a and h==i else e for e in t)
                   for h,t in enumerate(net))
        right=tuple(tuple(a if e==b and h==j else cast[e] for e in t)
                    for h,t in enumerate(k.net))
        out=left+right
        # One dot on an edge adjacent to the opened edge on the inserted side.
        dots=dots+(cast[next(e for e in k.net[j] if e!=b)],)
    faces(out)
    sides=tuple(merged(f,g,cast,gluing,vertex) for f,g in zip(piece.sides,k.sides))
    return Piece(out,sides,dots)


def intersection(piece):
    """Identify disks by the actual equator edges. Retain all seam constraints."""
    a,b=piece.sides
    n=a.count+b.count
    parent=list(range(n))
    def root(i):
        while parent[i]!=i:
            parent[i]=parent[parent[i]]
            i=parent[i]
        return i
    for e in a.edge:
        parent[root(a.edge[e])]=root(a.count+b.edge[e])
    names={}
    remap=[names.setdefault(root(i),len(names)) for i in range(n)]
    ix=[remap[:a.count],remap[a.count:]]
    con=[tuple(m[x] for x in t) for s,m in zip(piece.sides,ix) for t in s.constraints]
    return ix,list(admissible(len(names),con))


def rational_pair(piece):
    """Clear denominators over F2[X,Y,Z]. The expected answer is 1."""
    vs=piece.net
    faces(vs)
    for s in piece.sides:
        check(set(s.edge)=={e for t in vs for e in t},'mistaken boundary')
        check(2*s.arcs==len(vs)+4*s.tetra,'wrong seam endpoints')
    ix,colorings=intersection(piece)
    terms=[]
    for c in colorings:
        dot=Counter(c[ix[0][piece.sides[0].edge[e]]] for e in piece.dots)
        num=tuple(dot[i] for i in range(3))
        exps=[]
        for i,j in PAIRS:
            euler=0
            for s,m in zip(piece.sides,ix):
                rim=sum(c[m[x]] in (i,j) for x in s.edge.values())
                check(rim==len(vs),'bicolored boundary')
                count=sum(c[x] in (i,j) for x in m)
                euler+=len(vs)+s.tetra-rim-s.arcs+count
            check(euler%2==0,'not an even Euler number')
            exps.append(euler//2)
        check(sum(exps)==len(piece.dots),'not homogeneous of degree zero')
        terms.append((num,exps))
    common=[max([0]+[q[i] for _,q in terms]) for i in range(3)]
    den=poly((0,0,0),common)
    total=set()
    for num,w in terms:
        total^=poly(num,[x-y for x,y in zip(common,w)])
    check(total==den and den,'not the constant one')
    return dict(vertices=len(vs),edges=len(piece.sides[0].edge),
                face_sizes=sorted(Counter(map(len,faces(vs))).items()),dots=piece.dots,
                states=len(colorings),chi_over_two=sorted({tuple(q) for _,q in terms}),
                denominator=common,equal_terms=len(den))


def examples():
    report=choose()
    piece=block()
    piece.dots=(0,0,10)
    results=[rational_pair(piece)]
    for j in range(5):
        piece=insert(piece,(7*j+3)%len(piece.net),True,(3*j+1)%20)
        results.append(rational_pair(piece))
    for j in range(3):
        piece=insert(piece,sorted(piece.sides[0].edge)[10+j],False,(13*j+3)%30)
        results.append(rational_pair(piece))
    for i,r in enumerate(results):
        print(i,r['vertices'],len(r['dots']),r['states'],r['equal_terms'])
        check(r['states']==6*2**max(i-5,0),'multiplicity')
    return dict(common=report,splices=results)


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    result=(json.dumps(examples(),separators=(',',':'))+'\n').encode()
    if args.write:
        OUTPUT.write_bytes(result)
    check(result==OUTPUT.read_bytes(),'inconsistent splice audit')
    print('PASS two different movies and eight splices')
