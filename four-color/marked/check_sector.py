"""Cellular, polynomial and binary checks for the degree-zero sphere test."""
from __future__ import annotations
from collections import Counter,defaultdict
from itertools import combinations_with_replacement as pairs
from random import Random
import json,argparse

from check_residue import specimens,HERE
from check_moments import section,raw
from check_reach import make,evaluate,polynomial as mono
from residue import polynomial,origin,system,strip,sample
from sector import (dot,sectors,score,signature,double,choose,matrix,pair,report)
from moments import Frontier
from foam import check


def groups(piece,colors):
    """Find UV components in the disk-and-seam complex, directly."""
    parent={k:k for k in colors if colors[k]!=2}
    def root(e):
        while e!=parent[e]:
            e=parent[e]
        return e
    def connect(e,f):
        parent[root(e)]=root(f)
    for side in piece.sides:
        rep={}
        for e,d in side.edge.items():
            a=rep.setdefault(d,e)
            check(colors[e]==colors[a],"disk identity")
            if e in parent:
                connect(e,a)
        for t in side.constraints:
            check({colors[rep[d]]for d in t}=={0,1,2},"seam constraint")
            x,y=(rep[d] for d in t if rep[d] in parent)
            connect(x,y)
    return {frozenset(e for e in parent if root(e)==i) for i in set(map(root,parent))}


def independent(piece,t,terms,rows,stats):
    parts=defaultdict(dict)
    for c,w in terms:
        b=sum(1<<i for i,e in enumerate(t.axes) if c[e]!=2)
        key=frozenset(e for e in c if c[e]==1)
        check(key not in parts[b],"duplicate colored lift")
        parts[b][key]=c,w
    check(set(parts)=={z.projection for z in rows},"binary support")
    for row in rows:
        v=parts[row.projection]
        key=next(iter(v))
        c,w=v[key]
        check(len(v)==1<<row.components and w[0]==row.components-row.genus,"components or genus")
        u=groups(piece,c)
        check(len(u)==row.components,"connectivity")
        types={}
        for j in range(row.components):
            cell=frozenset(e for e,k in row.move.items()if k==1<<j)
            check(cell in u,"which sphere")
            after=v[key^cell][1]
            change=w[1]-after[1]
            check(w[0]==after[0] and w[2]-after[2]==-change,"Euler movement")
            check((1+change)%2==row.need>>j&1,"odd request")
            types[next(iter(cell))]=change
        for label,(col,chi) in v.items():
            check(w[1]-chi[1]==sum(g for e,g in types.items() if e in key^label),
                  "dependent changes")
        signature(t,row)
        stats["genera_"+str(row.genus)]+=1
        stats["groups"]+=1
        stats["lifts"]+=len(v)


def normalized(row):
    return tuple(sorted((tuple(sorted(e for e,u in row.move.items() if u==1<<j)),row.need>>j&1)
                       for j in range(row.components)))


def bit(terms,q):
    d,p=evaluate(terms,q)
    check(not p or p==mono((0,0,0),d),"not a bit")
    return int(bool(p))


def trial(piece,t,st,rng,same=None):
    rows=list(sectors(t))
    result=choose(t,rows=rows)
    check((result["status"]=="one")==(origin(t)["status"]=="one"),"origin mismatch")
    st[result["status"]]+=1
    if same is not None:
        simple=list(double(same))
        check(Counter(map(normalized,simple))==Counter(normalized(r)for r in rows if not r.genus),
              "thin independence")
        st["self"]+=1
    terms=raw(piece)
    independent(piece,t,terms,rows,st)
    if t.degree2<0 or t.degree2%2:
        return
    D=t.degree2//2
    st["largest_bits"]=max(st["largest_bits"],result["bits"])
    st["largest_dimension"]=max(st["largest_dimension"],max(result["dimensions"]))
    if "dots" in result:
        q=tuple(result["dots"])
        check(bit(terms,q)==polynomial(t,q)["origin"]==1,"bad constructive list")
        st["witnesses"]+=1
    axes=t.axes
    if D==2:
        A=matrix(t,rows)
        for e,f in pairs(sorted(t.label),2):
            check(pair(A,t,e,f)==score(rows,(e,f)),"pair tensor")
            st["matrix_probes"]+=1
    if not rows:
        return
    qs=list(pairs(axes,D))
    emitted=False
    for q in qs:
        out=score(rows,q)
        check(bit(terms,q)==out,"direct mismatch")
        st["direct"]+=1
        st["bright"]+=out
        emitted|=bool(out)
    check(emitted==("dots" in result),"basis completeness")
    for j in range(D):
        for _ in range(4):
            q=tuple(rng.choice(sorted(t.label))for _ in range(j))
            check(score(rows,q)==bit(terms,q)==0,"negative degree")
            st["lower_degree"]+=1
    pool=list(sorted(t.label))
    rng.shuffle(pool)
    restricted=pool[:min(4,len(pool))]
    out=choose(t,rows=rows,edges=restricted)
    want=any(score(rows,q) for q in pairs(restricted,D))
    check(("dots" in out)==want,"restricted basis")
    if want:
        check(set(out["dots"])<=set(restricted) and bit(terms,out["dots"])==1,"physical positions")
    st["restricted"]+=1


def long_check(k,m):
    w=tuple((i*i%5+i)%2 for i in range(m))
    a=strip(k,w)
    rows=list(sectors(a))
    b=strip(k,w,False)
    check([normalized(r)for r in rows if not r.genus]==
          [normalized(r)for r in sectors(b)if not r.genus],"compression changed feasible groups")
    mat=matrix(a,rows)
    expect={"D":(0,0,0,0,0,0,0,0),"C":(0,0,0,128,0,0,0,8),"S":(0,0,128,128,0,0,0,12)}
    check(mat==expect[k],"long form")
    hot=choose(a,rows=rows)
    check((k!="D")==("dots" in hot),"long state")
    if k!="D":
        check(polynomial(a,hot["dots"])["origin"]==1,"long dots")
    return dict(length=m,left=k,matrix=mat,result=hot)


def audit():
    rng=Random(671)
    st=Counter()
    for _,a,b in specimens():
        trial(section(a,b),system(a,b),st,rng,a if a==b else None)
    other=Counter()
    for k in "DCS":
        for w in [(),(0,),(1,)]:
            trial(make(k,w),strip(k,w),other,rng)
    examples={k:report(sample(k)if len(k)>1 else strip(k,()))for k in ("same","turn","D","C","S")}
    long=[long_check(k,m)for k in "DCS"for m in (13,300)]
    for kw in (dict(cap=0),dict(states=0)):
        try:
            choose(sample("turn"),**kw)
        except Frontier:
            continue
        raise ValueError("frontier reported dark")
    return json.loads(json.dumps(dict(counts=st,joined=other,examples=examples,long=long)))


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    r=audit()
    file=HERE/"sector.json"
    if args.write:
        file.write_bytes((json.dumps(r,indent=2)+"\n").encode())
    check(json.loads(file.read_bytes())==r,"sphere results changed")
    print("PASS",r["counts"],r["joined"])
