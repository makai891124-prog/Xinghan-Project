"""Construct a four-cube certificate on genuine rows, restricted to even squarefree complements."""
from math import isqrt,prod
from collections import Counter
from itertools import combinations
import json
from functools import lru_cache

N=10**12
a,b,c,x=17,241,251,257
M=isqrt(N)
arr=bytearray(M+1)
ps=[]
for p in range(2,M+1):
    if not arr[p]:
        ps.append(p)
        if p*p<=M:arr[p*p::p]=b'\x01'*((M-p*p)//p+1)
@lru_cache(None)
def prime(n):
    if n<2:return False
    if n<=M:return not arr[n]
    return all(n%p for p in ps if p*p<=n)

def fast(n):
    if n<2:return False
    if n<=M:return not arr[n]
    return pow(2,n-1,n)==1 and prime(n)
def stream(d,double):
    lo=N//(3*d)+1
    hi=2*N//(3*d)
    if double:
        for r in ps:
            if r**3<=N:continue
            if r*r>=hi:break
            for s in range(max(r+2,((lo-1)//r+1)|1),hi//r+1,2):
                if fast(s):yield (r,s)
    else:
        for r in range(lo|1,hi+1,2):
            if fast(r):yield (r,)
def selection(A,num):
    d=prod(A);hits=[]
    for rest in stream(d,len(A)==2):
        p=N-d*prod(rest)
        if fast(p):
            hits.append((p,*rest))
            if len(hits)==num:return hits
    raise ArithmeticError(str(A))
def proof():
    assert all(prime(p) and p**3<=N for p in (a,b,c,x))
    count=Counter();moment=Counter()
    cert=[];old=set()
    for D,t in [((a,b,c),1),((a,b,x),1),((a,c,x),1),((b,c,x),-1)]:
        assert prod(D)**2>N
        for i in (1,2,3):
            for A in combinations(D,i):count[A]+=(-1)**(i-1)*t
    for A,t in count.items():
        if not t:continue
        hits=selection(A,8*abs(t))
        for p,*rest in hits:
            assert p not in old and prime(p) and N<=3*p<=2*N and prod(A)*prod(rest)==N-p
            assert len(set(rest))==len(rest) and (len(A)+len(rest))%2==0 and all(prime(r) and r**3>N for r in rest)
            old.add(p)
            for k in range(0,len(A)+1):
                for B in combinations(A,k):
                    d=prod(B)
                    if d*d<=N:moment[d]+=1 if t>0 else -1
        cert.append([A,t,hits])
    assert len(old)==128 and moment[1]==16 and not any(v for d,v in moment.items() if d>1)
    return dict(N=N,axes=(a,b,c,x),labels=len(cert),rows=len(old),mass=moment[1],power=len(old),entries=cert)
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    print(json.dumps(proof(),indent=2))
