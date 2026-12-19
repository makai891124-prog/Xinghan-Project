"""Sharp cap examples with actual window primes. No GRH claim."""
from math import isqrt,prod
from itertools import combinations
from collections import defaultdict,Counter
from fractions import Fraction
import json

def prime(n):return n>1 and all(n%a for a in range(2,isqrt(n)+1))

def case(n):
    small=[q for q in range(2,isqrt(n)+1) if q**3<=n and prime(q)]
    rows=defaultdict(list)
    for p in range((n+2)//3,2*n//3+1):
        if prime(p):
            A=tuple(q for q in small if (n-p)%q==0)
            if A:rows[A].append(p)
    special=[]
    test={}
    axes=Counter()
    for A,ps in rows.items():
        res=1-len(A)+sum(prod(pair)**2<=n for pair in combinations(A,2))
        assert res in (0,-1)
        if res:
            assert len(A)==2 and prod(A)**2>n
            special.extend(ps)
            for q in A:axes[q]+=len(ps)
    h=len(special)
    assert h>=3
    b=next(k for k in range(1,5) if k*h>=2*k+4)
    test={p:b for p in special}
    for q,k in axes.items():
        assert len(rows[(q,)])>=k*b
        for p in rows[(q,)][:k*b]:test[p]=-1
    for q in small:
        assert sum(a for p,a in test.items() if (n-p)%q==0)==0
    for d in range(2,isqrt(n)+1):
        if prod(q for q in small if d%q==0)==d:
            assert sum(a for p,a in test.items() if (n-p)%d==0)==0
    total=sum(test.values())
    squares=sum(a*a for a in test.values())
    assert total==-h*b and squares==h*b*b+2*h*b and total**2>=2*squares
    assert (b-1)*h<2*(b-1)+4
    return dict(N=n,j=3,h=h,minimal_cap=b,sum=total,squares=squares,
         lower=str(Fraction(total**2,squares)), exceptional=sorted(special),assignments=sorted(test.items()))
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    print(json.dumps([case(n) for n in [9520,15708,23460,13300]],indent=2))
