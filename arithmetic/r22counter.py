"""Standard-library verification of an out-of-range coefficient and the exact box optimum."""
from math import isqrt
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import json

def prime(d):
    return d >= 2 and all(d%j for j in range(2,isqrt(d)+1))

def label(v):
    t=1
    for d in range(2,65):
        if d**3<=262404 and prime(d) and v%d==0:
            t*=d
    return t

def check():
    if not __debug__:raise RuntimeError('Do not use -O')
    obj=json.loads(Path(__file__).with_name('r22counter.json').read_bytes())
    n=obj['N']
    assert n==262404==4*3**2*37*197 and n%4==0 and 65**3>n
    labels=Counter(label(n-p) for p in range((n+2)//3,(2*n)//3+1) if prime(p))
    assert labels.pop(1)==2718 and len(labels)==317 and sum(labels.values())==4705
    rows={t:[d for d in range(2,isqrt(n)+1) if t%d==0] for t in labels}
    ids=sorted({d for v in rows.values() for d in v})
    assert ids==obj['columns'] and len(ids)==61
    # At label d, the row reads exactly d and its smaller divisors. Unit triangular.
    assert all(d in rows and rows[d][-1]==d for d in ids)
    assert sum(v for t,v in labels.items() if t%385==0)==25
    def energy(key):
        rank,b,*a=obj[key]
        assert rank==61-(key=='box') and b>0 and len(a)==len(ids)
        w=dict(zip(ids,a))
        R={t:b+sum(w[j] for j in v) for t,v in rows.items()}
        g={d:sum(labels[t]*R[t] for t in labels if t%d==0) for d in ids}
        if key=='free':
            assert all(z==0 for z in g.values())
            assert [d for d in ids if abs(w[d])>b]==[385]
            assert -1001169*b<1000000*w[385]<-1001168*b
        else:
            assert all(abs(z)<=b for z in w.values()) and w[385]==-b
            assert g[385]>0 and all(g[d]==0 for d in ids if d!=385)
        return F(sum(labels[t]*z*z for t,z in R.items()),b*b)
    e,f=energy('free'),energy('box')
    assert F(20566,10**9)<f-e<F(20567,10**9)
    print('exact N=262404',float(e),float(f),float(f-e))
if __name__=='__main__':check()

