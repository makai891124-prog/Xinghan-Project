"""Exhaustive count inside three specified cube-root bands, then greedy
packing into pairwise row-disjoint four-row certificates. No GRH check.
The smaller prime factor of any composite argument is found by trial division.
"""
from pathlib import Path
from math import isqrt
import sys,json
from itertools import product
from functools import lru_cache

sizes=[1200,2000,4096,6400,8192,10000]
def primes(n):
    m=bytearray([1])*(n+1)
    m[0:2]=bytes(2)
    for p in range(2,isqrt(n)+1):
        if m[p]:m[p*p::p]=bytes((n-p*p)//p+1)
    return [i for i in range(2,n+1) if m[i]]
pr=primes(isqrt(max(sizes)**3))
@lru_cache(None)
def isp(n):
    assert n<=max(sizes)**3
    if n<2:return False
    for p in pr:
        if p*p>n:return True
        if n%p==0:return False
    return True
def singletons(D,x):
    n=D**3
    for v in range(59*D*D//100+1,(61*D*D+99)//100):
        if isp(v) and isp(n-x*v):yield v
def solve(D):
    n=D**3
    pools=[[a for a in range(t*D//100+1,(t+1)*D//100+1) if isp(a)] for t in [75,77,79]]
    supp={a:singletons(D,a) for s in pools for a in s}
    out=[]
    for x,y,z in product(*pools):
        p=n-x*y*z
        if not isp(p):continue
        vs=[next(supp[q]) for q in (x,y,z)]
        out.append([x,y,z,p,*vs])
    return dict(n=n,axes=[len(s) for s in pools],blocks=out)
def check(c):
    n=c["n"];seen=set()
    assert n%4==0
    for a,b,d,p,u,v,t in c['blocks']:
        assert a<b<d and d**3<=n and (a*b)**2>n
        assert n-p==a*b*d
        ss=[a,b,d]
        assert all(isp(q) for q in ss)
        assert all(r**3>n and isp(r) for r in (u,v,t))
        for r in [p,n-a*u,n-b*v,n-d*t]:
            assert r not in seen and isp(r) and n<=3*r<=2*n
            seen.add(r)
    return len(seen)
def run():
    path=Path(__file__).with_suffix('.json')
    res=[]
    for D in sizes:
        c=solve(D);r=check(c)
        print(c['n'],c['axes'],len(c['blocks']),r,flush=True)
        res.append(c)
    if '--emit' in sys.argv:path.write_text(json.dumps(res,indent=1)+'\n',encoding='utf8')
    else:assert res==json.loads(path.read_bytes())
if __name__=='__main__':
    if not __debug__: raise RuntimeError()
    run()
