"""Exact independent certificate checker for the short row designs.
Trial division, integer cuts and rational linear algebra only."""
from math import isqrt,prod
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from collections import Counter
from functools import lru_cache
import json
D=Path(__file__).parent
def load(name):return json.loads((D/name).read_bytes())
@lru_cache(None)
def prime(p):
    return p>=2 and all(p%j for j in range(2,isqrt(p)+1))
def tags(n):
    U=[q for q in range(2,50) if q**3<=n and prime(q)]
    return {p:tuple(q for q in U if not (n-p)%q) for p in range((n+2)//3,2*n//3+1) if prime(p)}
def check(n,R):
    assert 22028<=n<=30000 and n%4==0 and len(R)<=31
    assert len(set(p for p,w in R))==len(R)
    T=tags(n)
    sq=F(0);col=Counter()
    for p,w in R:
        t=T[p];u=F(w)
        assert t and u
        sq+=u**2
        for k in range(len(t)+1):
            for U in combinations(t,k):
                a=prod(U)
                if a*a<=n:col[a]+=u
    assert col[1]==1 and all(v==0 for a,v in col.items() if a!=1)
    assert 0<sq<=F(1,2)
    return str(1/sq)

def proof(obj):
    n,k,D0,cols=[obj[v] for v in ('n','k','D','cols')]
    assert n==23276 and 28<=k<=30 and type(D0)==int and D0>0
    labels=Counter(t for t in tags(n).values() if t)
    permitted={prod(x) for t in labels for j in range(1,len(t)+1)
               for x in combinations(t,j) if prod(x)**2<=n}
    assert len(set(cols))==len(cols) and set(cols)<=permitted and all(type(d)==int for d in cols)
    nodes=leaves=0;gapmin=2*D0**2
    def visit(tree,lo,hi):
        nonlocal nodes,leaves,gapmin
        nodes+=1
        if tree is None:
            assert sum(lo.values())>k or sum(hi.values())<k
        elif isinstance(tree,dict):
            T=tuple(tree['t']);j=tree['bound']
            assert T in labels and type(j)==int and lo[T]<=j<hi[T]
            visit(tree['left'],lo,{**hi,T:j})
            visit(tree['right'],{**lo,T:j+1},hi)
        else:
            assert type(tree)==list and len(tree)==len(cols) and all(type(x)==int for x in tree)
            assert sum(lo.values())<=k<=sum(hi.values())
            leaves+=1;rem=k-sum(lo.values());E=0
            order=sorted([((D0+sum(x for d,x in zip(cols,tree) if prod(T)%d==0))**2,T)
                     for T in labels],reverse=True)
            for r,T in order:
                m=min(rem,hi[T]-lo[T])
                E+=r*(lo[T]+m);rem-=m
            assert rem==0 and E<2*D0**2
            gapmin=min(gapmin,2*D0**2-E)
    assert sum(labels.values())>=k
    visit(obj['tree'],dict.fromkeys(labels,0),{t:min(k,f) for t,f in labels.items()})
    return dict(k=k,nodes=nodes,weights=leaves,min_gap=str(F(gapmin,D0**2)))

def run():
    cert=load('r12select.json')
    assert [n for n,r in cert]==list(map(int,(D/'r12left.txt').read_text().split()))
    out=[[n,len(r),check(n,r)] for n,r in cert]
    assert [n for n,k,s in out if k>27]==[23276]
    assert max(r[1] for r in out)==31
    cuts=[proof(load('r12exc'+str(k)+'.json')) for k in [29,30]]
    assert [s['k'] for s in cuts]==[29,30]
    return dict(upper=out,exclusions=cuts)
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    print(json.dumps(run(),indent=2))
