"""Thin pair/triple criterion from JointRows.lean. Integer checks only, no singletons."""
from math import isqrt,comb
from fractions import Fraction
from itertools import combinations
from collections import Counter
from itertools import accumulate
import json

def sieve(n):
    mark=bytearray([1])*(n+1)
    mark[0]=mark[1]=0
    for p in range(2,isqrt(n)+1):
        if mark[p]:
            mark[p*p::p]=bytes((n-p*p)//p+1)
    return mark
def floor_root(n,k):
    a,b=0,n+1
    while a+1<b:
        v=(a+b)//2
        if v**k<=n:a=v
        else:b=v
    return a

def scan(n,j,test,frac_lo=26,frac_hi=72):
    X=floor_root(n,3)
    lower=max(floor_root(n,4)+1,frac_lo*X//100)
    upper=frac_hi*X//100
    Q=[a for a in range(lower,upper+1) if test(a) and n%a]
    lo=(n+j-1)//j;hi=n-lo
    T=[];P=[]
    assert all(a**4>n>=a**3 for a in Q)
    for a,b,c in combinations(Q,3):
        z=a*b*c
        if lo<=z<=hi and test(n-z):T.append((a,b,c))
    degrees=Counter(v for A in T for v in A)
    for a,b in combinations(Q,2):
        ab=a*b
        assert ab*ab>n
        lb=max(X+1,(lo+ab-1)//ab)
        ub=hi//ab
        hits=[k for k in range(lb|1,ub+1,2) if test(k) and test(n-ab*k)]
        P.append((a,b,len(hits)))
    t=len(T);L=len(Q)
    V=sum(d*d for d in degrees.values())
    pairs=sorted(v for a,b,v in P)
    prefix=[0]+list(accumulate(pairs))
    weights=sorted((degrees[q] for q in Q),reverse=True)
    upper=[0]+list(accumulate(weights))
    cases=[]
    for k in range(1,L):
        r=comb(k+1,2)
        h=pairs[r-1]
        m=weights[k-1]
        a=prefix[r]
        b=t-upper[k]
        cases.append((min(a,b),k,h,m,a,b))
    B,k,h,m,a,b=max(cases)
    M=sum(max(h-v,0) for v in pairs)
    excess=sum(max(v-m,0) for v in weights)
    assert M+a==h*comb(k+1,2)
    assert k*m+excess+b==t
    assert B>=0 and (M+B<=h*comb(k+1,2)) and (k*m+excess+B<=t)
    # Exact lower bound on all possible colorings. The same tradeoff c
    # is used for every k; both cutoffs are allowed to vary with k.
    floors=[]
    for i in range(0,L+1):
        r=comb(i,2)
        u=pairs[r-1] if r else 0
        v=weights[i-1] if i else max(weights,default=0)
        A=max(0,u*r-sum(max(u-x,0) for x in pairs))
        B0=max(0,t-i*v-sum(max(x-v,0) for x in weights))
        assert A==prefix[r] and B0==max(0,t-upper[i])
        floors.append((A,B0))
    den=600
    best,num=max((min(a0*(den-2*c)**2+b0*(3*c-den)**2 for a0,b0 in floors),c)
                 for c in range(den//3,den//2+1))
    assert best*25>=B*den**2
    return dict(N=n,j=j,Q=len(Q),P=sum(pairs),T=t,V=V,k=k,h=h,m=m,M=M,X=excess,
        internal_min=a,external_min=b,B=B,margin_pass=B>=50,c=str(Fraction(num,den)),lower=str(Fraction(best,den**2)),E_ge_2=best>=2*den**2)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    # Isolated samples. No assertion about localGRH and no interval coverage.
    samples=[10**6,10**7,2**24,20000000,30030000,2**25,2**26,10**8]
    samples+=list(range(90000000,90000256,4))
    mark=sieve(max(samples))
    rows=[scan(n,64,lambda x:mark[x]) for n in samples]
    print(json.dumps(dict(formula='B <= 25 E, and lower <= E by joint_envelope',band='floor(26*floor(cbrt N)/100) to floor(72*floor(cbrt N)/100), q^4>N and q prime not dividing N',margin_passed=sum(o['margin_pass'] for o in rows),passed=sum(o['E_ge_2'] for o in rows), total=len(rows),samples=rows),indent=2))
