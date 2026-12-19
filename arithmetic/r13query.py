"""Exact small instances of a single-prime divisibility decision tree.
The row index is hidden. Only the initial tag and the centre are visible.
A disjoint matching certifies a lower bound on cover size;
an explicit cover certifies the upper bound. No external packages."""
from math import isqrt,gcd
from collections import Counter
from pathlib import Path
import json
def sieve(n):
    s=bytearray([1])*(n+1)
    s[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if s[p]:s[p*p::p]=bytes((n-p*p)//p+1)
    return s
def cover(edges):
    # Branch on an edge only in a surviving component with no leaves.
    S=set(edges)
    C=[]
    while S:
        deg=Counter(q for pair in S for q in pair)
        leaf=next((p for p in sorted(deg) if deg[p]==1),None)
        if leaf is None:
            q=max(sorted(deg),key=deg.get)
            ns={p for edge in S if q in edge for p in edge if p!=q}
            A=[q]+cover({e for e in S if q not in e})
            B=sorted(ns)+cover({e for e in S if not ns.intersection(e)})
            return C+min(A,B,key=len)
        q=next(p for e in S if leaf in e for p in e if p!=leaf)
        S={e for e in S if q not in e}
        C.append(q)
    return C
def test(n,s):
    x,y=[q for q in range(2,90) if s[q] and n%q][:2]
    d=x*y
    assert y**3<=n
    lo=(n+3*d-1)//(3*d);hi=2*n//(3*d)
    A=[q for q in range(lo,hi+1) if s[q] and q**3>n and s[n-d*q]]
    edges=[]
    for u in range(2,isqrt(hi)+1):
        if not s[u] or u**3<=n:continue
        edges.extend((u,v) for v in range(max(u+1,(lo+u-1)//u),hi//u+1)
                     if s[v] and s[n-d*u*v])
    assert not set(A).intersection(q for e in edges for q in e)
    C=cover(edges)
    assert all(u in C or v in C for u,v in edges)
    cert=json.loads(Path(__file__).with_name('r13match.json').read_bytes())[str(n)]
    matching=len(cert)
    assert all((u,v) in edges for u,v in cert)
    assert len({q for e in cert for q in e})==matching*2
    assert matching==len(C)
    assert all(3*(n-d*r)>=n and 3*(n-d*r)<=2*n for r in A+[u*v for u,v in edges])
    if n==23276:assert (len(A),edges)==(24,[(29,31)])
    return dict(n=n,d=d,left=len(A),right=len(edges),pay_all=len(A)+len(edges)
         if A and edges else 0,matching=matching,cover=sorted(C),
         worst=min(len(A),len(C)),height=max([u for u,v in edges]+[0]) if A else 0)
def run():
    N=[23276,100000,1000000,4000000,10000000,16777216]
    s=sieve(max(N))
    return [test(n,s) for n in N]
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    print(json.dumps(run()))

