"""Construct 1,000 disjoint four-row certificates at N=10^12.
Fermat is a rejection filter. Trial division certifies every accepted prime."""
from r12cover import primes
from math import isqrt,prod
from itertools import combinations
from functools import lru_cache
import json
N=10**12
P=primes(isqrt(N))
@lru_cache(None)
def trial(n):
    if n<2:return False
    for q in P:
        if q*q>n:return True
        if n%q==0:return False
    return True
def prime(n):
    return pow(2,n-1,n)==1 and trial(n)
def singles(q):
    for v in range(((N+3*q-1)//(3*q))|1,2*N//(3*q)+1,2):
        if prime(v) and prime(N-v*q):yield [N-v*q,v]
    raise ValueError(q)

def run(limit=1000):
    A=[q for q in P if 7500<=q<=8500]
    stream={q:singles(q) for q in A}
    result=[]
    for T in combinations(A,3):
        p=N-prod(T)
        if prime(p):
            result.append([T,p,[next(stream[q]) for q in T]])
            if len(result)==limit:break
    assert len(result)==limit
    return result
if __name__=='__main__':print(json.dumps(run()))
