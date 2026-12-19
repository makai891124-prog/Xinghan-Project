"""Reconstruct each cohort without relying on the sieve or cover search.
Only division by precomputed trial primes is used. Test two sides separately."""
from pathlib import Path
from math import isqrt
import json
root=Path(__file__).resolve().parent
def check():
    cases=json.loads((root/'r13query.json').read_bytes())
    cert=json.loads((root/'r13match.json').read_bytes())
    ps=[]
    def prime(n):
        if n<2:return False
        for p in ps:
            if p*p>n:break
            if n%p==0:return False
        return True
    hi=max(r["n"] for r in cases)
    for i in range(2,isqrt(hi)+1):
        if prime(i):ps.append(i)
    for case in cases:
        n,d=case['n'],case['d']
        a,b=[q for q in ps if n%q][:2]
        assert d==a*b and b**3<=n
        # Reconstruct all admissible cofactors k, independently of their class.
        A=[];E=set()
        small=[q for q in ps if q**3<=n]
        for k in range((n+3*d-1)//(3*d),2*n//(3*d)+1):
            if any(k%q==0 for q in small):continue
            p=n-k*d
            if not prime(p):continue
            assert 3*p>=n and 3*p<=2*n
            q=next((x for x in ps[:isqrt(k)] if x*x<=k and k%x==0),None)
            if q is None:
                A.append(k)
            else:
                r=k//q
                assert r**3>n and prime(r)
                if q<r:E.add((q,r))
        assert len(A)==case['left'] and len(E)==case['right']
        assert not set(A).intersection(x for e in E for x in e)
        cover=set(case['cover']);match=cert[str(n)]
        assert all(cover.intersection(e) for e in E)
        assert all((u,v) in E for u,v in match)
        assert len({x for e in match for x in e})==2*len(match)==2*len(cover)
        assert case['worst']==min(len(A),len(cover))
        print(n,d,len(A),len(E),case['worst'],flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    check()
