"""Face graphs and independent cell checks for reach.py. Offline only."""
from collections import Counter,defaultdict,deque
from dataclasses import replace
from itertools import combinations_with_replacement as pairs, product
from functools import lru_cache
import ast,re,json,argparse

from check_span import geometry,section,raw,orient_first,glued
from check_foam import poly
from check_shore import rings
from reach import (ARMS,LIT,FAR,GOAL,SOURCE,MID,pin,parts,cost,choose,physical,
                   tail,bright_pairs,tap)
from span import base,DIR,unit
from foam import check
from moments import orient


def join(p,cut,b):
    a,c=glued(orient_first(p,cut),b,True)
    rank={e:i for i,e in enumerate(sorted(a.sides[0].edge))}
    return replace(a,net=tuple(tuple(rank[e] for e in t) for t in a.net),
            sides=tuple(replace(o,edge={rank[e]:v for e,v in o.edge.items()}) for o in a.sides)),{
                e:rank[v] for e,v in c.items()}


def make(k,w):
    a,b=parts()[k],parts()["Y"]
    p=section(a,a)
    cut=ARMS
    for x in w:
        p,tr=join(p,cut,section(base(2),base(5+5*x)))
        cut=tuple(tr[e] for e in (4,6,9))
    p,tr=join(p,cut,section(b,b))
    check(tr==tail(len(w)),"right edge mapping")
    check(Counter(map(orient,p.net))==Counter(map(orient,physical(len(w)))),"physical stars")
    return p


def lean():
    file=DIR.parent.parent/"Lean"/"FifteenReachMask.lean"
    s=file.read_text("utf8")
    def array(line):
        return ast.literal_eval(re.search(r"\[[0-9,\s]+\]",line)[0])
    t=s.split("def lcols ")[1].split("theorem lf_eq")[0]
    for k,v in zip("DCSY",("dark","common","split","far")):
        p=pin(k)
        check(array(s.split("def "+v+"Rows")[1])==list(p.mask),"Lean masks")
        a=t.split("def rcols" if k=="Y" else "| "+k+" =>")[1]
        check(Counter(array(a))==Counter(p.factors),"Lean one-side factors")


def dual(net):
    f=rings(net)
    star=defaultdict(set)
    for j,t in enumerate(f):
        for x in t:
            star[x].add(j)
    d=[set()for _ in f]
    check(len({tuple(sorted(v)) for v in star.values()})==len(star),"nonsimple dual")
    for a,b in star.values():
        d[a].add(b);d[b].add(a)
    return star,d


def paths(adj,source):
    q=deque(source)
    dist={i:0 for i in q}
    parent={i:None for i in q}
    while q:
        a=q.popleft()
        for b in sorted(adj[a]):
            if b not in dist:
                q.append(b)
                dist[b]=1+dist[a]
                parent[b]=a
    check(len(dist)==len(adj),"disconnected")
    return dist,parent


def transfer(net,left,right):
    s,g=dual(net)
    def port(a):
        if isinstance(a,tuple):
            return [s[y]&s[z] for x,y,z in [a,a[1:]+a[:1],a[2:]+a[:2]]]
        return [set().union(*(s[x] for x in a))]
    def row(u):
        d=paths(g,sorted(u))[0]
        return tuple(min(d[i] for i in t) for t in port(right))
    return tuple(row(u) for u in port(left))


def corners():
    a,h,b=parts()["C"].net,base(2).net,parts()["Y"].net
    for src in (range(18,36),LIT,[18]):
        check(transfer(a,list(src),ARMS)==(SOURCE,),"left port")
    check(transfer(h,(2,5,0),(4,6,9))==MID,"matrix")
    for dst in (range(18,39),FAR):
        check(transfer(b,(4,8,0),list(dst))==((1,),(1,),(2,)),"right port")
    check(tuple(tuple(v[0] for v in transfer(b,(4,8,0),[i])) for i in (22,26))==GOAL,
          "tied winners")


def travel(m):
    g=physical(m)
    geometry(g)
    tr=tail(m)
    s,d=dual(g)
    far={tr[e] for e in range(18,39)}
    f=rings(g)
    dist,par=paths(d,sorted(set().union(*(s[i] for i in range(18,36)))))
    dst=1+min(dist[j]for e in far for j in s[e])
    cost0,e=cost(m)
    x,y=choose("S",m)["pair"]
    check(cost0==dst and y==tr[e],"distance to entire far region")
    dist,par=paths(d,sorted(s[x]))
    j=min(sorted(s[y]),key=dist.get)
    walk=[y]
    while par[j] is not None:
        p=par[j]
        a,=set(f[j])&set(f[p])
        walk.append(a)
        j=p
    walk.append(x)
    walk=walk[::-1]
    check(all(s[a]&s[b] for a,b in zip(walk,walk[1:])) and len(walk)==dst+1,"geodesic")
    check((x,y) in bright_pairs("S",m) and max(map(len,f))<=10,"witness or face size")
    return dict(m=m,vertices=len(g),distance=dst,walk=walk)


@lru_cache(None)
def polynomial(e,h):
    return frozenset(poly(e,h))


def evaluate(terms,dots):
    """Full common-denominator numerator. Each coefficient lives in F2."""
    den=tuple(max([0]+[t[i]for _,t in terms])for i in range(3))
    value=set()
    for c,t in terms:
        e=[0,0,0]
        for x in dots:
            e[c[x]]+=1
        value.symmetric_difference_update(polynomial(tuple(e),tuple(a-b for a,b in zip(den,t))))
    return den,value


def two(terms,x,y):
    d,p=evaluate(terms,(x,y))
    check(not p or p==polynomial((0,0,0),d),"not a constant")
    return int(bool(p))


def verify_screen(k):
    q=parts()[k]
    states=raw(section(q,q))
    bag=Counter((t,tuple(c[i] for i in range(18))) for c,t in states)
    check(all(v%2==0 for v in bag.values()),"unpaired near history")
    return len(states),len(bag)


def probe(k,w,full):
    p=make(k,w)
    geometry(p.net)
    terms=raw(p)
    check(len(terms)==(144 if k=="D" else 72) and all(sum(t)==2 for c,t in terms),
          "multiplicity, degree")
    for i,x in enumerate(w,1):
        check(all((c[tap(i)]==c[4])==bool(x) for c,t in terms),"incompatible center")
    check(all(c[5]==c[4 if k=="S" else 0]for c,t in terms),"incompatible left")
    on=bright_pairs(k,len(w))
    total=0
    approx={}
    for e in range(72+12*len(w)):
        sig=tuple(c[e] for c,t in terms)
        approx[e]=next((i for i in approx if tuple(c[i] for c,t in terms)==sig),e)
    cache={}
    for i,j in pairs(approx,2):
        key=(i,j) if full else tuple(sorted((approx[i],approx[j])))
        if key not in cache:
            cache[key]=two(terms,*key)
        check(cache[key]==int((i,j) in on),"cell disagreement")
        total+=1
    return dict(k=k,w=list(w),states=len(terms),pairs=total,full=full,computed=len(cache),bright=len(on))


def audit():
    lean()
    corners()
    tests=[probe(k,w,m==0) for m in range(4) for k in "DCS"
           for w in product((0,1),repeat=m)]
    motion=[travel(m) for m in [*range(19),22,35,48,81,147,300]]
    return dict(end_checks={k:verify_screen(k)for k in "DCSY"},
                motion=motion,cases=tests,physical_pairs=sum(t["pairs"] for t in tests),
                computed=sum(t["computed"]for t in tests),
                direct=sum(t["computed"]for t in tests if t["full"]))


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    r=audit()
    file=DIR/"reach.json"
    if args.write:
        file.write_bytes((json.dumps(r,indent=2)+"\n").encode())
    check(json.loads(file.read_bytes())==json.loads(json.dumps(r)),"reach changed")
    print("PASS",r["physical_pairs"],"pairs,",r["computed"],"polynomials,",len(r["motion"]),"routes")
