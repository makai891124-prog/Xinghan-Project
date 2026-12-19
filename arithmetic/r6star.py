"""Check the eight-pattern criterion on the central windows by exact integer arithmetic.
The large star uses trial division for every primality acceptance.
"""
import json
from bisect import bisect_left,bisect_right
from collections import Counter
from math import isqrt,prod

def sieve(n):
    flag=bytearray([1])*(n+1)
    flag[0]=flag[1]=0
    for p in range(2,isqrt(n)+1):
        if flag[p]:
            flag[p*p::p]=bytes((n-p*p)//p+1)
    return [p for p in range(2,n+1) if flag[p]]

def check(primes):
    labels=[()]*100001
    step=passed=triple=0
    fails=[]
    nthree=0
    unresolved=[]
    weighted=0
    tri_or_three=0
    for n in range(22028,100001,4):
        while primes[step]**3<=n:
            q=primes[step]
            for y in range(q,100001,q):
                labels[y]+=(q,)
            step+=1
        H=Counter(labels[n-p] for p in primes[bisect_left(primes,(n+2)//3):bisect_right(primes,2*n//3)])
        T=[A for A in H if len(A)>=2 and (A[0]*A[1])**2>n and all(H[(q,)]>=3 for q in A)]
        pairs=[(min(H[(q,)] for q in A),H[A]) for A in T if len(A)==2]
        three=sum(1 for L,_ in pairs if L>=8)>=3
        nthree+=three
        tri=any(len(A)==3 for A in T)
        tri_or_three+=tri or three
        good=False
        for L in {L for L,_ in pairs}:
            counts=[v for u,v in pairs if u>=L]
            M,K=sum(counts),max(counts)
            if L*M>=2*(L+M+K):
                good=True
                break
        weighted+=good
        if not good and not tri:
            unresolved.append([n,pairs])
        if tri:
            triple+=1
        elif len(T)>=8:
            passed+=1
        else:
            fails.append([n,len(T)])
    return dict(case_count=19494,triple=triple,eight_if_no_triple=passed,remaining=fails,three=nthree,triple_or_three=tri_or_three,weighted=weighted,unresolved=unresolved)

def star(primes):
    n=10**12
    lo=(n+2)//3
    hi=2*n//3
    def prime(v):
        if v==2:return True
        if v<2 or v%2==0 or pow(2,v-1,v)!=1:return False
        for p in primes:
            if p*p>v:return True
            if v%p==0:return False
        return v<=10**12
    def rows(A,k):
        d=prod(A)
        assert all(prime(q) and q**3<=n for q in A)
        start=max(10001,(lo+d-1)//d)
        out=[]
        for u in range(start|1,hi//d+1,2):
            p=n-d*u
            if prime(u) and prime(p):
                assert u**3>n and lo<=p<=hi
                out.append([p,u])
                if len(out)==k:return out
        raise ValueError(A)
    V=[q for q in primes if 1000<q<1100][:9]
    E=[(V[0],q) for q in V[1:]]
    assert len(E)==8 and all((a*b)**2>n for a,b in E)
    out=[[list(A),rows(A,k)] for A,k in [((q,),3) for q in V]+[(e,1) for e in E]]
    assert len({p for A,L in out for p,u in L})==35
    return dict(N=n,j=3,center=V[0],labels_rows=out)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    primes=sieve(10**6)
    print(json.dumps(dict(central=check(primes),star=star(primes)),separators=(',',':')))
