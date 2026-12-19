"""Certify the seven local capacity tests at N=10^12.
The surplus rows certify a count, over and above the 203 signed rows.
"""
from r6even import prime,primes,N,lo,hi,run,verify
from itertools import combinations
from collections import Counter,defaultdict
from math import prod
import json

def witness():
    base=run()
    assert verify(base)['squares']==203
    anchor=base['anchors']
    need=Counter()
    for A in anchor:
        row=Counter((q,) for q in A)
        for a,b in combinations(A,2):
            assert (a*b)**2<=N and (3*a*b)**2>N
            row.update([(3,),(3,a),(3,b),(3,a,b)])
        assert sum(row.values())==28
        assert all(prod(t)**2>N for t in combinations(A,3))
        for X in row:need[X]=max(need[X],7*row[X])
    out=defaultdict(list)
    for X,n in sorted(need.items()):
        d=prod(X)
        if len(X)==2:extra=(p for p in primes if p>10000 and p*p*d<=hi)
        else:extra=(1,)
        for r in extra:
            k=d*r
            start=max((lo+k-1)//k,10001,r+1)
            for y in range(start|1,hi//k+1,2):
                p=N-k*y
                if prime(y) and prime(p):
                    out[X].append([p,sorted(X+((r,) if r!=1 else ())+ (y,))])
                    if len(out[X])==n:break
            if len(out[X])==n:break
        assert len(out[X])==n, (X,n,len(out[X]))
    rows=[[p,f] for a in sorted(out) for p,f in out[a]]
    assert len(set(p for p,f in rows))==len(rows)
    check=Counter()
    for p,f in rows:
        assert prime(p) and lo<=p<=hi and prod(f)==N-p and all(prime(q) for q in f)
        assert len(f) in (2,4) and len(set(f))==len(f)
        check[tuple(q for q in f if q**3<=N)]+=1
    assert check==need and len(anchor)==len(set(tuple(a) for a in anchor))==7
    return dict(N=N,base=anchor,labels=len(need),auxiliary=len(rows),rows=rows)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    print(json.dumps(witness(),separators=(',',':')))
