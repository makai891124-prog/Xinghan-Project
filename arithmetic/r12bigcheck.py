"""Independent certification of the 4,000 prime rows by trial division."""
from collections import Counter
from math import isqrt,prod
from itertools import combinations
from pathlib import Path
import json
from functools import lru_cache
N=10**12
@lru_cache(None)
def yes(n):
    if n<2 or n>N:return False
    if n%2==0:return n==2
    for d in range(3,isqrt(n)+1,2):
        if n%d==0:return False
    return True
def run():
    rows=set();occ=Counter()
    for T,p,s in json.loads(Path(__file__).with_name('r12million.json').read_bytes()):
        assert len(T)==len(set(T))==len(s)==3
        assert all(yes(q) and q**3<=N for q in T)
        assert all((q*r)**2>N for q,r in combinations(T,2))
        assert N-p==prod(T) and yes(p) and N<=3*p<=2*N and p not in rows
        rows.add(p);occ.update(T)
        for q,(b,v) in zip(T,s):
            assert q*v==N-b and v**3>N and yes(v) and yes(b) and N<=3*b<=2*N
            assert b not in rows
            rows.add(b)
    assert len(rows)==4000
    return dict(rows=len(rows),axes=len(occ),max_use=max(occ.values()),packs=len(rows)//4)
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    print(json.dumps(run()))
