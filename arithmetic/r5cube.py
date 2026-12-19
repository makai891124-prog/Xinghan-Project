"""Positive lower bound from signed Boolean cubes, with exact rational checking."""
from fractions import Fraction as F
from itertools import combinations
from math import prod,isqrt
from collections import Counter
from bisect import bisect_left,bisect_right
import json

def faces(d):
    return [a for k in range(1,len(d)+1) for a in combinations(d,k)]

def find(n,hist):
    # First try a single face with its multiplicities. Then add the least
    # expensive possible face at each step, charging overlaps in full.
    cubes={d:faces(d) for d in hist if prod(d)**2>n}
    cubes={d:s for d,s in cubes.items() if all(a in hist for a in s)}
    costs={d:sum(F(1,hist[a]) for a in s) for d,s in cubes.items()}
    if not costs:return ()
    best=min(costs,key=costs.get)
    if costs[best]<=F(1,2):return (best,)
    count=Counter()
    chosen=[]
    q=0
    while costs and len(chosen)<9:
        d=min(costs,key=costs.get)
        q+=costs.pop(d)
        chosen.append(d)
        count.update(cubes[d])
        if 2*q<=len(chosen)**2:
            return tuple(chosen)
        for k in costs:
            costs[k]+=sum(F(2,hist[a]) for a in cubes[k] if a in cubes[d])
    return ()

def certify(n,H,D):
    # D carries only over-budget coordinates. Its inverse Boolean transform
    # yields a vector on observed nonempty cells. A direct column test is
    # included, independent of the alternating cancellation proof.
    assert D and all(prod(d)**2>n for d in D)
    coeff=Counter()
    for d in D:
        for a in faces(d):coeff[a]+=1 if len(a)%2 else -1
    assert all(H[a]>0 for a in coeff)
    columns={prod(b) for a in coeff for b in faces(a) if prod(b)**2<=n}
    mass=sum(coeff.values())
    q=sum(F(u*u,H[a]) for a,u in coeff.items())
    assert all(sum(u for a,u in coeff.items() if prod(a)%k==0)==0 for k in columns)
    assert mass==len(D) and 0<2*q<=mass**2
    return F(mass**2,q)

def run():
    top=100000
    pflag=bytearray([1])*(top+1)
    pflag[:2]=bytes(2)
    for p in range(2,isqrt(top)+1):
        if pflag[p]:pflag[p*p::p]=bytes((top-p*p)//p+1)
    primes=[p for p in range(2,top+1) if pflag[p]]
    stop=0
    examples={}
    missing=[]
    counts=Counter()
    records=[]
    for n in range(22028,top+1,4):
        if n>=stop:
            base=[p for p in primes if p**3<=n]
            stop=min(top+1,primes[len(base)]**3)
            labels=[tuple(q for q in base if v%q==0) for v in range(stop)]
        H=Counter(labels[n-p] for p in primes[bisect_left(primes,(n+2)//3):bisect_right(primes,2*n//3)])
        chosen=find(n,H)
        if not chosen:
            missing.append(n)
            continue
        bound=certify(n,H,chosen)
        counts[len(chosen)]+=1
        records.append([n,[prod(d) for d in chosen],str(bound)])
        if n in (22028,23276,30000,50000,100000):
            examples[n]=dict(cubes=chosen,cells={prod(a):H[a] for d in chosen for a in faces(d)},bound=str(bound))
    return dict(group_sizes=dict(counts),missing=missing,examples=examples,certificates=records)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    print(json.dumps(run(),separators=(',',':')))