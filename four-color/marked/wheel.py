"""Exact dot readings for the fixed mirrored prism movie, without colors.

Column i consists of its two rails, labelled X_i, and the rung to i+1.
All four routines plan, routes, paired and totals work without a movie
search, sector enumeration, polynomial expansion or Tait assignment.
"""
from __future__ import annotations
from collections import Counter
from functools import lru_cache
from math import comb
from foam import check,reductions
from moments import movie
from spheres import belts,dual


@lru_cache(maxsize=64)
def columns(n):
    """Give addresses in dual(belts(n,1)); drop both pole names afterwards."""
    check(type(n) is int and n>=3,"prism size")
    g=dual(belts(n,1))
    cols=tuple((g[i][0],g[n+i][2],g[i][1])for i in range(n))
    check(sorted(v for c in cols for v in c)==list(range(3*n)),"addresses")
    for i,(x,y,r) in enumerate(cols):
        z,w,_=cols[(i+1)%n]
        check(g[i]==(x,r,z) and g[n+i]==(w,r,y),"rotation")
    return cols


def film(n):
    """Verify the geometry by peeling r_0 through r_(n-1), always in order."""
    g=dual(belts(n,1))
    t=g
    path=[]
    for i,(x,y,r) in enumerate(columns(n)):
        m,t=next((m,w)for m,w in reductions(t)if m[:2]==("zip",r))
        path.append(m)
        check(sum((m[2]==m[3],m[4]==m[5]))==int(i>0)+int(i==n-1),"disk count")
    a=movie(g,path)
    check(a.seeds==n,"disk count")
    X=[a.labels[x]for x,y,r in columns(n)]
    check(sorted(X)==[1<<i for i in range(n)],"disk coordinates")
    for i,(x,y,r)in enumerate(columns(n)):
        check(a.labels[y]==X[i] and a.labels[r]==X[i]^X[(i+1)%n],"forms")
    check(Counter(a.factors)==Counter(a.labels[e]for x,y,r in columns(n)for e in (x,r)),
          "factor list")
    return a


def plan(n):
    cols=columns(n)
    out=[cols[0][0]] if n%2 else []
    for i in range(n%2,n,2):
        out.extend([cols[i][0]]*2)
    return tuple(out)


def parts(n,dots):
    check(len(dots)==n and all(type(e)is int and 0<=e<3*n for e in dots),"dot list")
    c=Counter(dots)
    return tuple((c[x]+c[y],1+c[r])for x,y,r in columns(n))


def routes(n,dots):
    """List all surviving coefficient paths. A path is NOT a coloring."""
    a=parts(n,dots)
    choices=[]
    for start in range(3):
        prev=start
        path=[]
        for d,q in a:
            u=2-d-prev
            v=q-u
            if not (0<=u<=2 and 0<=v<=2 and u!=v):
                break
            path.append(v)
            prev=v
        else:
            if prev==start:
                choices.append(tuple(path))
    check(len(choices)<=2,"too many returns")
    return tuple(choices)


def read(n,dots):
    return len(routes(n,dots))%2


def paired(n,probes):
    """One fixed top-rail dot in column 0 when n is odd. Then pairs."""
    k=n//2
    check(len(probes)==k and all(type(e)is int and 0<=e<3*n for e in probes),"probes")
    support={}
    for i,(x,y,r) in enumerate(columns(n)):
        support[x]=support[y]={i}
        support[r]={i,(i+1)%n}
    hits=set().union(*(support[e]for e in probes))
    return sum(set(range(n%2+b,n,2))<=hits for b in (0,1))%2


def cubes(n):
    """Binary support of the paired experiment. Output is exponential in n."""
    a=(1<<n)-1
    def half(p):
        out={a}
        for i in range(n%2+p,n,2):
            out|={v^(1<<i)for v in out}
        return out
    return half(0)^half(1)


def twice(n,dots):
    """The two cancellation types in the three-state test."""
    a=parts(n,dots)
    if all(q==2 for d,q in a):
        return all(d==0 for d,q in a)
    return all(q in (1,3) and d+int(q==3)+int(a[i-1][1]==3)==1
               for i,(d,q)in enumerate(a))


def trace_power(a,n):
    def product(x,y):
        return [[sum(i*j for i,j in zip(u,v))for v in zip(*y)] for u in x]
    b=[[int(i==j)for i in range(len(a))] for j in range(len(a))]
    while n:
        if n%2:
            b=product(b,a)
        a=product(a,a)
        n//=2
    return sum(row[i]for i,row in enumerate(b))


def totals(n):
    """Unordered physical multisets of n dots, vertices and addresses fixed."""
    check(type(n)is int and n>=3,"prism size")
    ways=trace_power([[3,4,5],[1,2,3],[0,1,1]],n)
    cancel=trace_power([[2,1],[1,0]],n)+1
    k=n//2
    return dict(total=comb(4*n-1,n),ways=ways,two=cancel,one=ways-2*cancel,
                zero=comb(4*n-1,n)-ways+cancel,paired=2*(4**k-(1 if n%2 else 2)),
                rail_vectors=2**n-2)


if __name__=="__main__":
    for n in range(3,11):
        print(n,plan(n),read(n,plan(n)),totals(n))
