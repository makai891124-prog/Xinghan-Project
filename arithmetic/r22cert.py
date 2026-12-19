"""Independent verifier for 19494 centers. Uses only integer arithmetic and Fraction."""
from pathlib import Path
from fractions import Fraction
from math import gcd,prod,isqrt
from functools import lru_cache
from collections import Counter
from bisect import bisect_left,bisect_right
import json,sys
D=Path(__file__).resolve().parent
def prime(q):
    return q>=2 and all(q%t for t in range(2,isqrt(q)+1))
P=[q for q in range(2,66667) if prime(q)]
Q=[q for q in P if q<=46]
@lru_cache(None)
def terms(v):
    return [k for k in range(2,317) if v%k==0]
def check(c,rows,ids,w):
    rank,b,*coeff=w
    assert b>0 and len(ids)==len(coeff)
    cv=[0]*317
    for j,t in zip(ids,coeff):cv[j]=t
    normal=[0]*317
    energy=0
    total=0
    for t,r in rows:
        y=b
        for j in r:y+=cv[j]
        h=t*y
        energy+=h*y
        total+=h
        for j in r:normal[j]+=h
    assert all(normal[j]==0 for j in ids)
    assert energy==total*b
    return Fraction(total,b)
def binary(rows):
    pivots={}
    for _,r in rows:
        mask=0
        for j in r:mask|=1<<j
        while mask:
            i=mask.bit_length()
            if i not in pivots:
                pivots[i]=mask
                break
            mask ^= pivots[i]
    return len(pivots)
def verify():
    primes=set(P)
    if not __debug__:raise RuntimeError('Do not use -O')
    ex={}
    g=Counter()
    def rec(tag,v,n):
        for k,e in [('min',1),('max',-1)]:
            j=tag+'_'+k
            if j not in ex or ex[j][1]*e>v*e:ex[j]=[n,v]
    def row(n,z,a,m,s,b,w):
        G=prod(p for p in Q if p**3<=n)
        c=Counter(gcd(n-p,G) for p in P[bisect_left(P,(n+2)//3):bisect_right(P,2*n//3)])
        assert c.pop(1,0)==z and len(c)==m and sum(c.values())==a
        rows=[(t,[k for k in terms(v) if k*k<=n]) for v,t in c.items()]
        ids=sorted(set(j for t,r in rows for j in r))
        low=[j for j in ids if j**4<=n]
        singles=[j for j in ids if j in Q]
        A,B,C=(check(c,rows,T,y) for T,y in [(low,s),(singles,b),(ids,w)])
        mass=[0]*317
        for rep,rr in rows:
            for j in rr:mass[j]+=rep
        cost=Fraction(sum(mass[j]*k**2 for j,k in zip(ids,w[2:])),w[1]**2)
        rec('unit_max',Fraction(max(map(abs,w[2:])),w[1]),n)
        rec('quadratic_per_active',cost/a,n)
        rec('quadratic_per_E',cost/C,n)
        if set(low)<=set(singles):assert A>=B
        assert C>=2 and A>=C and B>=C
        gold=sum((n-p in primes) for p in P[bisect_left(P,(n+2)//3):bisect_right(P,2*n//3)])
        assert 0<gold<=z
        rec('official_minus_semis',C+gold,n)
        rec('pair_count',gold,n)
        rec('missing_exact_label',sum(x not in c for x in ids),n)
        g['all_have_exact_label']+=all(x in c for x in ids)
        g['has_no_composites']+=ids==singles
        g['all_prime_equal_with_extra']+=C==B and ids!=singles
        assert w[0]==len(ids) and s[0]==len(low) and b[0]==len(singles)
        rec('Eall',C,n)
        rec('Eprime',B,n)
        rec('Elow',A,n)
        rec('prime_to_all',(B-C)/B,n)
        rec('low_to_all',(A-C)/A,n)
        rec('extra',len(ids)-len(singles),n)
        rec('Efrac',C/a,n)
        g['rank_all_columns']+=binary(rows)==len(ids)
        g['reported_rank_drop']+=w[0]!=len(ids)
        g['all_better_than_prime']+=C<B
        g['all_better_than_low']+=C<A
        g['prime_better_than_low']+=B<A
        g['low_includes_composite']+=not set(low)<=set(singles)
        g['centers']+=1
        g['normal_equations']+=len(ids)+len(low)+len(singles)
        g['active_rows']+=a
        g['empty_rows']+=z
        if n in (22028,23276,30000,50000,100000):
            print('case',n,z,a,len(low),len(singles),len(ids),round(float(A),7),round(float(B),7),round(float(C),7),flush=True)
    with (D/'r22solve.jsonl').open(encoding='ascii') as f:
        for n in range(22028,100001,4):
            data=json.loads(next(f))
            assert data[0]==n
            row(*data)
        assert not f.read(1)
    for j,(n,v) in ex.items():
        print(j,n,round(float(v),10))
    print(json.dumps(g),flush=True)
    out={'counts':dict(g),'extremes':{j:[n,str(v)] for j,(n,v) in ex.items()}}
    path=D/'r22numbers.json'
    if '--emit' in sys.argv:path.write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
    else:assert json.loads(path.read_bytes())==out
if __name__=='__main__':verify()

