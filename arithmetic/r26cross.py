from pathlib import Path
from math import prod
from itertools import combinations,chain
import json
import sympy as sp
def verify():
    if not __debug__:raise RuntimeError("Turn off -O")
    source=json.loads(Path(__file__).with_name('r26blue.json').read_bytes())
    N=source['N']
    used=set()
    for g,expected in zip(source['groups'],(47,103),strict=True):
        nlist=[prod(z) for z in g]
        assert N==8*10**15 and len(set(nlist))==len(nlist)==expected
        allcols=[]
        for n in nlist:
            assert N<=3*n<=2*N and sp.isprime(N-n)
            factors=sp.factorint(n)
            assert all(k==1 for k in factors.values())
            visible=sorted(p for p in factors if p**3<=N)
            C={prod(z) for k in range(1,len(visible)+1) for z in combinations(visible,k) if prod(z)**2<=N}
            assert any(p in C and not sp.isprime(p) for p in C)
            assert all(len(sp.factorint(p))<=2 for p in C)
            allcols.append(C)
        cols=sorted(set.union(*allcols))
        A=sp.Matrix([[int(u in v) for u in cols] for v in allcols])
        T=A[:,list(A.rref()[1])]
        v=sp.ones(A.rows,1)
        w=(T.T*T).inv()*T.T*v
        r=v-T*w
        assert r.dot(r)==2 and r.T*A==sp.zeros(1,len(cols))
        print('rows/columns/rank/minimum',len(nlist),len(cols),T.cols,r.dot(r))
        print('residual multiset',[(str(a),list(r).count(a)) for a in sorted(set(r))])
    
        assert not used.intersection(nlist)
        used.update(nlist)
if __name__=='__main__':verify()
