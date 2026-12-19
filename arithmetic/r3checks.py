"""Small adversarial experiments for the Xinghan observation and sieve models.
Only the Python standard library is used. Run with Python 3.10+ and assertions enabled.
"""
from itertools import combinations, product
from math import isqrt, prod
from collections import defaultdict
from fractions import Fraction
import json

def check_observations():
    tested = 0
    for k in range(1, 8):
        cube = range(2**k)
        cost = sum(b.bit_count() for b in cube)
        assert cost == k*2**(k-1)
        for B in range(1,2**k):
            u = [1 + (-1)**a.bit_count() if a & B == a else 1 for a in cube]
            assert min(u)>=0 and u[B]!=1
            for c in cube:
                diff = sum(u[a]-1 for a in cube if a & c == c)
                assert diff == ((-1)**B.bit_count() if c == B else 0)
            tested+=1
    u,v=(2,1,0,1),(1,2,1,0)
    def reads(x):
        return [sum(w for a,w in enumerate(x) if a&c==c) for c in range(4)]
    assert reads(u)==[4,2,1,1] and reads(v)==[4,2,1,0]
    return tested

def check_tree():
    even = [a for a in range(8) if a.bit_count()%2==0]
    odd = [a for a in range(8) if a.bit_count()%2==1]
    for w in [3,6]:
        assert sorted(a&w for a in even)==sorted(a&w for a in odd)==[i for i in range(8) if i&w==i]
    assert 7 in odd and 7 not in even
    assert not any(a==b and b==c and c!=a for a,b,c in product((0,1),repeat=3))
    return {'even':even,'odd':odd,'windows':[3,6]}

def check_witness():
    count=0
    for r,b in [(1,2),(2,2),(3,2),(3,3)]:
        I=set(range(r+b))
        F=[set(c) for c in combinations(I,r)]
        for W in F:
            X=I-W
            assert len(X)==b and not (W & X)
            assert all(V & X for V in F if V!=W)
            count+=1
    return count

def sieve_test(N,j=3):
    assert N%4==0 and j**3<N
    prime=bytearray([1])*N
    prime[0]=prime[1]=0
    for i in range(2,isqrt(N)+1):
        if prime[i]:
            prime[i*i:N:i]=bytes(1+(N-1-i*i)//i)
    base=[d for d in range(2,isqrt(N)+1) if d**3<=N and prime[d]]
    rows=defaultdict(list)
    for p in range((N+j-1)//j,(j-1)*N//j+1):
        if prime[p]:
            rows[tuple(d for d in base if (N-p)%d==0)].append(p)
    numpat=len(set(rows)|{()})
    degree=numpat.bit_length()-1
    pool={q for a in rows for k in range(1,min(degree,len(a))+1) for q in combinations(a,k)}
    expensive=[q for q in pool if prod(q)**2>N]
    eligible=[(a,b) for a,b in combinations(base,2) if (a*b)**2>N and
              rows.get((a,)) and rows.get((b,)) and rows.get((a,b))]
    chosen=[]
    for a,b in eligible:
        if not (rows[(a,)] and rows[(b,)]): continue
        up,vp,tp=rows[(a,)].pop(),rows[(b,)].pop(),rows[(a,b)].pop()
        chosen.append((a,b,up,vp,tp))
        if len(chosen)==6: break
    assert len({p for entry in chosen for p in entry[2:]})==3*len(chosen)
    for a,b,x,y,z in chosen:
        for p,pat in [(x,(a,)),(y,(b,)),(z,(a,b))]:
            assert prime[p] and N<=j*p<=(j-1)*N
            assert tuple(d for d in base if (N-p)%d==0)==pat
            assert (a*b)**2>N
    original=[p for p in range((N+j-1)//j,(j-1)*N//j+1) if prime[p]]
    semis=0
    for p in original:
        z=N-p
        r=next((e for e in range(2,isqrt(z)+1) if z%e==0),z)
        semis+=int(r*r<=z and r**3>N and prime[z//r])
    assert sum(prime[N-p] for p in original)+semis==len(rows[()])
    return dict(N=N,j=j,window_rows=len(original),semis=semis,patterns=numpat,max_order=degree,required_candidates=len(pool),
                too_expensive=len(expensive),prime_rows=sum(prime[N-p] for p in rows[()]),
                empty_rows=len(rows[()]),triples=chosen,extra_lower_bound=str(Fraction(len(chosen),3)))

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run without -O")
    results=dict(hidden_queries=check_observations(),tree=check_tree(),private_witnesses=check_witness(),
                 windows=[sieve_test(n) for n in (22028,30000,50000,100000,262144)])
    assert all(len(case['triples'])==6 for case in results['windows'])
    print(json.dumps(results,indent=2))
