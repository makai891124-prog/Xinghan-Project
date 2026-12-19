"""Decide optimum >= 2 by exact PSD tests after eliminating all nonsingleton columns."""
from collections import Counter
from itertools import combinations
from bisect import bisect_left,bisect_right
from math import prod
from functools import lru_cache
from r9single import primes_to,optimum
import json

@lru_cache(None)
def allcols(S):
    return sorted(prod(U) for k in range(1,len(S)+1) for U in combinations(S,k))

def eliminate(mat,k):
    n=len(mat)
    last=1
    for i in range(k):
        a=mat[i]
        if a[i]<0:return None
        if a[i]==0:
            if any(a[i+1:]):return None
            continue
        for j in range(i+1,n):
            b=mat[j]
            for u in range(j,n):
                x,rem=divmod(b[u]*a[i]-a[j]*a[u],last)
                assert rem==0
                b[u]=x
        last=a[i]
    return last

def one(n,H):
    D={tuple(c for c in allcols(S) if c*c<=n):m for S,m in H.items() if len(S)>1}
    single={T[0]:m for T,m in H.items() if len(T)==1}
    V=sorted(single,key=lambda x:-single[x])
    L=sorted(set().union(*D)-set(V))
    C=L+V+[1]
    pos={x:i for i,x in enumerate(C)}
    assert len(pos)==len(C)
    M=[[0]*len(C) for _ in C]
    for T,h in D.items():
        I=sorted([pos[t] for t in T])+[len(C)-1]
        for t,i in enumerate(I):
            a=M[i]
            for j in I[t:]:a[j]+=h
    M[-1][-1]-=2
    l=len(L)
    den=eliminate(M,l)
    assert den and den>0
    A=[row[l:] for row in M[l:]]
    for k in range(len(V)+1):
        for I in combinations(range(len(V)),k):
            G=[row.copy() for row in A]
            for i in I:
                d=single[V[i]]*den
                G[i][i]+=d
                G[i][-1]+=d
                G[-1][-1]+=d
            if eliminate(G,len(G)) is not None:
                return [V[i] for i in I],D
    return None,D

def check():
    prime=primes_to(100000)
    tags=[()] * 100001
    j=0
    hist=Counter()
    examples={}
    fail=[]
    import hashlib
    sha=hashlib.sha256()
    for n in range(22028,100001,4):
        while prime[j]**3<=n:
            x=prime[j];j+=1
            for u in range(x,100001,x):tags[u]+=(x,)
        H=Counter(tags[n-p] for p in prime[bisect_left(prime,(n+2)//3):bisect_right(prime,2*n//3)])
        U,D=one(n,H)
        if U is None:fail.append(n);continue
        sha.update((str(n)+' '+str(U)+'\n').encode())
        k=len(U)
        hist[k]+=1
        if k not in examples or n==23276 or n%1024==0:
            e=optimum({**D,**{(x,):H[x,] for x in U}})
            assert e>=2
            if U:assert optimum({**D,**{(x,):H[x,] for x in U[:-1]}})<2
            if k not in examples or n==23276:examples[k]=[n,U,str(e)]
    assert sum(hist.values())+len(fail)==19494
    return dict(least=sorted(hist.items()),examples=examples,unresolved=fail,choices_sha256=sha.hexdigest())
if __name__=='__main__':
    if not __debug__:raise ValueError('enable assertions')
    print(json.dumps(check(),separators=(',',':')))
