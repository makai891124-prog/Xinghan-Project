"""A weighted projection certificate for three true Boolean cubes. No float operations."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction
from math import prod,gcd
import json,sys
N=8*10**15
U=200000
cases=[[3,7,11,13,17,19,23,29,31],[37,41,43,47,53,59],[97,101,103,107,109]]
def choose(A):
    return [tuple(t) for i in range(1,len(A)+1) for t in combinations(A,i)]
def K(A):
    return 1+sum(prod(t)**2<=N for t in choose(A))
def repeat(A):
    k=K(A);m=2**len(A)-k
    return (2*k+m-1)//m
def find(job):
    t,n=job
    import sympy as sp
    from r25find import certify
    out=[]; d=prod(t);a=max(U,N//(3*d))
    while len(out)<n:
        a=int(sp.nextprime(a))
        assert 3*d*a<2*N
        if sp.isprime(N-d*a):out.append((*t,a))
    return out,certify([out],N,U)['proofs']
path=Path(__file__).with_suffix('.json')
def create():
    from concurrent.futures import ProcessPoolExecutor
    table={};rows=[]
    work=[(t,repeat(A)) for A in cases for t in choose(A)]
    with ProcessPoolExecutor(max_workers=5) as pool:
        for i,(row,cert) in enumerate(pool.map(find,work,chunksize=2)):
            rows.append([t[-1] for t in row]);table.update(cert)
            if i%50==0:print('cells',i,'certified primes',len(table),flush=True)
    path.write_text(json.dumps(dict(rows=rows,proofs=table),separators=(',',':')),'utf8')
def verify():
    if not __debug__: raise RuntimeError("Run without -O")
    b=json.loads(path.read_bytes())
    primes={2}
    for p in sorted(map(int,b['proofs'])):
        a,fac=b['proofs'][str(p)]
        assert p>2 and 1<a<p and all(int(q) in primes and 1<=e<p for q,e in fac.items())
        assert prod(int(q)**e for q,e in fac.items())==p-1
        assert pow(a,p-1,p)==1
        assert all(gcd(pow(a,(p-1)//int(q),p)-1,p)==1 for q in fac)
        primes.add(p)
    assert U**3==N
    i=0;ls=set();total=Fraction()
    for A in cases:
        assert set(A)<=primes and len(A)==len(set(A)) and max(A)<=U
        T=choose(A);k=K(A);D=len(T)+1
        B=[()] + [t for t in T if prod(t)**2<=N]
        scale=repeat(A)
        Y=[]
        for t in T:
            v=b['rows'][i];i+=1;assert len(v)==scale
            for a in v:
                n=prod(t)*a;l=N-n
                assert a>U and a in primes and l in primes and N<3*l<=2*N and l not in ls
                ls.add(l)
            Y.append(sum((-1)**len(set(t)&set(s)) for s in B))
        assert sum(y*y for y in Y)==k*(D-k)
        assert sum(Y)==D-k
        assert all(sum(y for t,y in zip(T,Y) if set(s)<=set(t))==0 for s in B[1:])
        lower=Fraction(scale*(D-k),k)
        assert lower>=2 and lower*(scale-1)<2*scale
        total+=lower
        print('axes',len(A),'full size',D,'paid',k,'copies',scale,'rows',scale*(D-1),'exact',lower)
    assert len(b['rows'])==i
    print('centres',1,'distinct rows',len(ls),'primes incl. recursive factors',len(primes),'joint exact',total)
    print('36**64',36**64)
if __name__=='__main__':
    if '--create' in sys.argv:create()
    verify()
