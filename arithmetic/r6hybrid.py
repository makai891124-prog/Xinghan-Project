"""Independent mixed support at N = 10^12. Use 6 low designs and 5
mutually disjoint triples above the fourth root. Check every coloring.
"""
import json
from fractions import Fraction
from itertools import combinations
from math import prod
from r6even import prime,primes,N,lo,hi,run,verify
def proof():
    data=run()
    verify(data)
    low=data['rows'][:6*29]
    used=set(p for p,s,f in low)
    assert len(used)==174
    assert all(all(q**4<=N for q in f if q**3<=N) for p,s,f in low)
    pool=[p for p in primes if 7000<=p<=7400]
    triples=[]
    Q=[]
    while len(triples)<5:
        tri=next(t for t in combinations(pool,3) if lo<=N-prod(t)<=hi and prime(N-prod(t)))
        triples.append(tri)
        Q+=list(tri)
        pool=[p for p in pool if p not in tri]
    assert len(set(Q))==15 and all(q**3<=N<q**4 and prime(q) for q in Q)
    rows=[]
    def record(f):
        p=N-prod(f)
        assert p not in used and prime(p) and lo<=p<=hi and len(f)==3 and all(prime(q) for q in f)
        assert len(set(f))==3 and all(q in Q or q**3>N for q in f)
        used.add(p)
        rows.append([p,sorted(f)])
    for a in triples:record(a)
    for a,b in combinations(Q,2):
        n=0
        for r in primes:
            if r<10001:continue
            if r*a*b>hi:break
            if prime(N-a*b*r):
                record([a,b,r])
                n+=1
                if n==4:break
        assert n==4,(a,b,n)
    # Recompute exact label masks from the complete prime factorizations.
    mask=lambda A:sum(1<<Q.index(q) for q in A if q**3<=N)
    T=[mask(f) for p,f in rows[:5]]
    P=[mask(f) for p,f in rows[5:]]
    assert all(a.bit_count()==2 for a in P)
    assert all(a.bit_count()==3 for a in T)
    B=min(sum((a&U)==a for a in P)+sum((a&U)==0 for a in T) for U in range(1<<15))
    assert B==4
    lowSum=sum(s for p,s,f in low)
    lowSq=sum(s*s for p,s,f in low)
    columns={}
    for p,s,f in low:
        for r in range(1,len(f)+1):
            for S in combinations(f,r):
                d=prod(S)
                if all(q**3<=N for q in S) and d*d<=N:
                    columns[d]=columns.get(d,0)+s
    assert all(x==0 for x in columns.values())
    L=Fraction(lowSum**2,lowSq)
    H=Fraction(B,25)
    assert L<2 and H<2 and L+H>=2
    return dict(N=N,j=3,low='r6even.json first 174 rows',Q=Q,margin=B,
                lower_low=str(L),lower_high=str(H),combined=str(L+H),distinct_rows=len(used),
                upper_band=rows)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    print(json.dumps(proof(),separators=(',',':')))
