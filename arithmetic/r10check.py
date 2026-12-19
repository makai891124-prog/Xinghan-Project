"""Independent verification via exact rational dual columns on real prime rows."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt,prod
from pathlib import Path
import json
from functools import lru_cache

@lru_cache(None)
def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
P=tuple(q for q in range(2,47) if prime(q))
def subsets(A):
    yield from (tuple(q for j,q in enumerate(A) if mask>>j&1) for mask in range(1<<len(A)))

def verify(record):
    n,centers,rows=record
    assert type(n) is int and 1<=len(centers)<=2
    assert len(rows)==len(set(rows))
    f=Counter()
    for p in rows:
        assert type(p) is int and n<=3*p<=2*n and prime(p)
        tag=tuple(q for q in P if q**3<=n and (n-p)%q==0)
        assert tag
        f[tag]+=1
    load=Counter()
    for T in centers:
        assert T==sorted(set(T)) and prod(T)**2>n and all(x in P and x**3<=n for x in T)
        for A in subsets(T):
            if A:load[A]+=1
    assert set(load)==set(f)
    # Give each chosen row of label A charge z(A)/f(A).
    # Check every *hit* legal nonconstant column directly. Unhit columns are zero.
    cov=Counter()
    sq=F(0)
    for A,k in load.items():
        z=k*(-1)**(len(A)-1)
        sq+=F(z*z,f[A])
        for C in subsets(A):
            d=prod(C)
            if d*d<=n:cov[d]+=z
    assert all(v==0 for d,v in cov.items() if d!=1)
    assert cov[1]==len(centers) and 0<2*sq<=cov[1]**2
    return n,tuple(sorted(map(len,centers))),len(rows),F(cov[1]**2,sq),len(f)

def run():
    if not __debug__:raise ValueError("Do not use -O")
    with (Path(__file__).parent/'r10cert.jsonl').open(encoding='utf8') as file:
        data=[verify(json.loads(line)) for line in file]
    assert [a[0] for a in data]==list(range(22028,100001,4))
    stats=Counter(str(a[1]) for a in data)
    return dict(checked=len(data),types=dict(stats),rows=sum(a[2] for a in data),
        min_rows=min(a[2] for a in data),max_rows=max(a[2] for a in data),
        max_labels=max(a[4] for a in data),attaining_two=sum(a[3]==2 for a in data),
        at23276=[str(k) for k in data[(23276-22028)//4]])
if __name__=='__main__':print(json.dumps(run(),indent=2))
