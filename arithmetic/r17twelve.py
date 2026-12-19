"""Recheck the full-visible and singleton witnesses by integer trial division."""
from r15end import isp
from math import prod
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
import json,sys
from pathlib import Path
N=10**12
low=[733,739,751,821]
high=[1451,1423,1423,1399]
sets=[low]+[list(b)+[h] for b,h in zip(combinations(low,3),high)]
def find():
    rows=[(N-prod(a),a) for a in sets]
    for q in low+sorted(set(high)):
        v=next(v for v in range(N//(2*q)|1,N//q,2) if isp(v) and isp(N-q*v))
        rows.append((N-q*v,[q,v]))
    return rows
def verify(rows):
    assert len(rows)==len(set(p for p,a in rows))==12
    assert [a for p,a in rows[:5]]==sets
    charge=[2]+[-1]*4+[1]*4+[1,2,1]
    hist=Counter()
    w={q:Q(-2,3) for q in low+high}
    w.update({1:Q(1),1423:Q(-1,3),733*821:Q(1),739*751:Q(4,3)})
    assert all(d*d<=N for d in w)
    for (p,a),c in zip(rows,charge):
        assert N<=3*p<=2*N and isp(p)
        assert len(a)==len(set(a)) in (2,4)
        assert p+prod(a)==N and all(isp(q) for q in a)
        tag=[q for q in a if q**3<=N]
        assert tag
        assert sum(v for d,v in w.items() if (N-p)%d==0)==Q(c,3)
        for j in range(len(tag)+1):
            for b in combinations(tag,j):
                if prod(b)**2<=N:hist[prod(b)]+=c
    assert hist[1]==6 and all(not v for k,v in hist.items() if k!=1)
    assert sum(c*c for c in charge)==18
    print('12 rows verified, dual energy bound',Q(hist[1]**2,sum(c*c for c in charge)))
if __name__=='__main__':
    assert __debug__
    path=Path(__file__).with_suffix('.json')
    if '--emit' in sys.argv:path.write_bytes(json.dumps(find(),indent=1).encode())
    verify(json.loads(path.read_bytes()))

