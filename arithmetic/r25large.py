"""Stand-alone exact verifier. Run with Python >=3.10. No external imports."""
from pathlib import Path
from math import gcd,prod
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
def verify():
    if not __debug__:raise RuntimeError('Do not use -O')
    d=json.loads(Path(__file__).with_name('r25large.json').read_bytes())
    N,U=d['N'],d['U']
    assert N==8*10**15==U**3 and N%4==0
    # By induction: a has order p-1 in the unit group modulo p.
    proved={2}
    for p in sorted(map(int,d['proofs'])):
        assert p>=3
        a,fac=d['proofs'][str(p)]
        assert 1<a<p and all(int(q) in proved and 1<=k<p for q,k in fac.items())
        assert prod(int(q)**k for q,k in fac.items())==p-1
        assert pow(a,p-1,p)==1
        assert all(gcd(pow(a,(p-1)//int(q),p)-1,p)==1 for q in fac)
        proved.add(p)
    used=set()
    assert list(map(len,d['groups']))==[8,12,50]
    for rows,charges in zip(d['groups'],[[1,1,1,-1]*2,[2,1,1,2,1,1,1,1,-1,-1,-1,-1],[-1,-1,1,1,1]*10]):
        moment=Counter();labels=[];record=[]
        for f,y in zip(rows,charges):
            assert len(f)==3 and all(a in proved for a in f)
            l=N-prod(f)
            assert l in proved and N<=3*l<=2*N and l not in used
            used.add(l)
            A=sorted(p for p in set(f) if p**3<=N)
            assert A and all((p*q)**2>N for p,q in combinations(A,2))
            if len(rows)>8:assert len(set(f))==3
            if len(rows)==50:
                assert len(A) in [2,3] and all(720*U<1000*p<=725*U for p in A)
                assert all(1020*U<1000*p<=1040*U for p in f if p not in A)
            if len(rows)==8:
                assert (len(A),len(set(f))) in [(1,2),(3,3)]
            for p in A:moment[p]+=y
            labels.append(A)
            record.append((l,A))
        assert all(v==0 for v in moment.values())
        energy=Fraction(sum(charges)**2,sum(y*y for y in charges))
        assert energy==2
        # Matching weights give equality in each separate group.
        w={p:-Fraction(1,2) if len(rows)==8 else -Fraction(2,5) for p in moment}
        if len(rows)==12:
            special=set([labels[0][0],labels[3][0],*labels[6]])
            w={p:-Fraction(1 if p in special else 2,3) for p in moment}
        assert sum((1+sum(w[p] for p in A))**2 for A in labels)==energy
        print('rows',len(rows),'axes',len(moment),'exact energy',energy,'example',record[0])
    assert len(used)==70
    print('N',N,'distinct outer primes',len(used),'recursively certified primes incl 2',len(proved))
if __name__=='__main__':verify()
