"""Even-factor witnesses in a real N=10^12 window, using only trial division.
A base-2 Fermat rejection step accelerates the search. Acceptance is always
by a complete trial divisor scan, including for all the large primes.
"""
from math import isqrt,prod
from functools import lru_cache
from itertools import combinations
from collections import Counter
import json
N=10**12
lo=(N+2)//3
hi=2*N//3
def sieve(top):
    f=bytearray([1])*(top+1)
    f[0]=f[1]=0
    for q in range(2,isqrt(top)+1):
        if f[q]:f[q*q::q]=bytes((top-q*q)//q+1)
    return [i for i in range(top+1) if f[i]]
primes=sieve(isqrt(N))
@lru_cache(None)
def prime(n):
    assert n<=N
    if n==2:return True
    if n<2 or n%2==0 or pow(2,n-1,n)!=1:return False
    for q in primes:
        if q*q>n:return True
        if n%q==0:return False
    return True

def run():
    pool=[q for q in primes if 770<=q<=895]
    choose=[]
    for a in combinations(pool,4):
        v=prod(a)
        if lo<=v<=hi and prime(N-v):
            choose.append(a)
            if len(choose)==7:break
    assert len(choose)==7
    used=set()
    rows=[]
    def put(fac,s):
        p=N-prod(fac)
        assert lo<=p<=hi and p not in used and prime(p) and all(map(prime,fac))
        assert len(fac)%2==0 and len(set(fac))==len(fac)
        used.add(p)
        rows.append([p,s,sorted(fac)])
    def complete(tup,s):
        d=prod(tup)
        start=max((lo+d-1)//d,10001)
        for y in range(start|1,hi//d+1,2):
            p=N-d*y
            if p not in used and prime(y) and prime(p):
                put(tup+(y,),s)
                return
        raise ValueError(tup)
    def pair(q,s):
        for r in primes:
            if r<10001:continue
            d=3*q*r
            if d*r>hi:break
            for y in range(max((lo+d-1)//d,r+1)|1,hi//d+1,2):
                p=N-d*y
                if p not in used and prime(y) and prime(p):
                    put((3,q,r,y),s)
                    return
        raise ValueError(q)
    for a in choose:
        put(a,1)
        for q in a:complete((q,),-1)
        for x,y in combinations(a,2):
            assert (x*y)**2<=N<(3*x*y)**2
            complete((3,x,y),-1)
            pair(x,1)
            pair(y,1)
            complete((3,),-1)
    return dict(N=N,j=3,marker=3,anchors=choose,rows=rows)

def verify(data):
    assert data['N']==N and data['j']==3
    rows=data['rows']
    assert len(set(r[0] for r in rows))==len(rows)
    tests=Counter()
    sizes=Counter()
    for p,s,f in rows:
        assert prime(p) and lo<=p<=hi and prod(f)==N-p and all(prime(q) for q in f)
        assert len(f) in (2,4) and s in (-1,1)
        a=sorted(set(q for q in f if q**3<=N))
        assert len(a)>0
        sizes[len(f)]+=1
        for r in range(1,len(a)+1):
            for b in combinations(a,r):
                d=prod(b)
                if d*d<=N:tests[d]+=s
    assert all(v==0 for v in tests.values())
    total=sum(s for p,s,f in rows)
    sq=sum(s*s for p,s,f in rows)
    assert 2*sq<=total**2 and sq>0
    return dict(signed_sum=total,squares=sq,columns=len(tests),factor_counts=dict(sizes))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Python assertions required')
    res=run()
    res['verified']=verify(res)
    print(json.dumps(res,indent=2))
