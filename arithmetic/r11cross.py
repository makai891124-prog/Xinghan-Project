"""Exact reconstruction of two certificates on the two sides of the cube-root cutoff."""
from r11star import N,prod,ps,fast,stream
from collections import Counter
from itertools import combinations
from math import isqrt
from bisect import bisect_right
import json
T=(349,359,373)
d=prod(T)
def check(rows):
    def prime(n):
        return n >= 2 and all(n%p for p in ps[:bisect_right(ps,isqrt(n))])
    count=Counter();norm=0;seen=set()
    for a,p,A,R in rows:
        assert p not in seen and N<3*p<=2*N and prime(p)
        seen.add(p)
        terms=A+R
        assert len(set(terms))==len(terms) and len(terms)%2==0 and N-p==prod(terms)
        assert all(prime(q) for q in terms)
        assert tuple(q for q in terms if q**3<=N)==A
        for k in range(len(A)+1):
            for B in combinations(A,k):
                b=prod(B)
                if b*b<=N:count[b]+=a
        norm+=a*a
    assert all(v==0 for k,v in count.items() if k!=1)
    assert count[1]**2%norm==0
    return dict(rows=len(seen),mass=count[1],power=norm,lower=count[1]**2//norm)
def verify():
    Y=[];Z=[];W=[]
    for q in ps:
        if 3*d*q>=2*N:break
        if 3*d*q<N or not fast(N-d*q):continue
        if q**3>N:Z.append((2,N-d*q,T,(q,)))
        else:
            assert min(T)*q>isqrt(N)
            Y.append((-3,N-d*q,T+(q,),()))
            g=(v for (v,) in stream(q,False) if fast(N-q*v))
            for _ in range(3):
                v=next(g);W.append((1,N-q*v,(q,),(v,)))
    assert (len(Y),len(Z),len(W))==(22,33,66)
    small=[(1,p,A,R) for _,p,A,R in Z[:6]+W[:18:3]]+[(-1,p,A,R) for _,p,A,R in Y[:6]]
    large=Z+Y+W
    a=check(small);b=check(large)
    assert a['lower']==2 and b['lower']==11
    return dict(N=N,T=T,d=d,small=a,large=b,short_example_rows=small,large_example_rows=large)
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    print(json.dumps(verify(),indent=2))
