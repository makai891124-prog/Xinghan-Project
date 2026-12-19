"""Finite certificate for a single fifth-root band. Only integer decisions and rational bounds."""
import json,sys
from itertools import combinations
from pathlib import Path
from math import prod,gcd
from fractions import Fraction
from collections import Counter
import numpy as np
here=Path(__file__).resolve().parent
def verify():
    if not __debug__:raise RuntimeError("Run without -O")
    o=json.loads((here/'r27blue.json').read_bytes())
    N=o['N'];assert N==7910506851707460 and N%4==0
    primes={2}
    for p in sorted(map(int,o["proofs"])):
        a,fac=o['proofs'][str(p)]
        assert p>2 and 1<a<p and all(int(q) in primes and 1<=e<p for q,e in fac.items())
        assert prod(int(q)**e for q,e in fac.items())==p-1
        assert pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//int(q),p)-1,p)==1 for q in fac)
        primes.add(p)
    A=o['axes'];D,Q,P=o['groups']
    assert [len(A),len(D),len(Q),len(P)]==[23,1000,5000,2000]
    assert len(A)==len(set(A)) and set(A)<=primes
    assert 3*min(A)**5>N and 3*max(A)**5<2*N
    assert max(A)**3<=N and max(A)**4<N<min(A)**6
    cols=[()]+[(p,) for p in A]+list(combinations(A,2))
    m=len(cols);z={v:i for i,v in enumerate(cols)}
    G=np.zeros((m,m),dtype=np.int64)
    buckets=[];used=set()
    for r,grp in enumerate((D,Q,P),3):
        tally=Counter()
        for t in grp:
            n=prod(t);p=N-n
            assert p in primes and p not in used and N<3*p<2*N and len(t)==5
            used.add(p)
            s=sorted(set(t));assert set(s)<=set(A) and len(s)==r and max(Counter(t).values())<=2
            v=[z[u] for a in range(3) for u in combinations(s,a)]
            tally[tuple(s)]+=1
            G[np.ix_(v,v)]+=1
        buckets.append((len(tally),max(tally.values())))
    def incidence(group,k):
        loc=list(combinations(A,k));table={e:i for i,e in enumerate(loc)}
        M=np.zeros((len(loc),len(group)),dtype=np.int64)
        for j,t in enumerate(group):
            for e in combinations(sorted(set(t)),k):M[table[e],j]=1
        return M
    B=incidence(D,2);C=incidence(Q,1);R=incidence(Q,2)
    V=incidence(P,1);W=incidence(P,2)
    for L,a in [(B,2),(C,350)]:
        E=L@L.T-a*np.eye(len(L),dtype=np.int64)
        K=10**9
        T=np.rint(np.linalg.cholesky(E-np.eye(len(L))*.01)*K).astype(np.int64).astype(object)
        H=E.astype(object)*K*K-T@T.T
        assert all(H[i,i]>sum(abs(H[i,j]) for j in range(len(L)) if i!=j) for i in range(len(L)))
    Delta=max(R.sum(axis=1));assert Delta<=500
    M=10**9
    p=np.full(len(P),M//len(P),dtype=np.int64)
    q=np.rint(C.T@np.linalg.solve(C@C.T,.8*(V@p))).astype(np.int64)
    assert int(max(abs(q)))<=M and int(max(abs(p)))<=M
    d=np.rint(B.T@np.linalg.solve(B@B.T,15*(R@q)-6*(W@p))).astype(np.int64)
    assert int(max(abs(d)))<=M
    sq=lambda x:sum(int(a)**2 for a in x)
    assert sq(5*(C@q)-4*(V@p))*10**12<=350*25*M*M
    assert sq(B@d-15*(R@q)+6*(W@p))*10**10<=M*M
    assert sq(q)*10**8 <= (186**2)*M*M  # q norm <= .0186
    assert sq(d)*10**6 <= (544**2)*M*M
    print('spectral witness: alpha >= 350, beta >= 2, Delta',Delta)
    print('rows',len(used),'primes',len(primes),'distinct supports and max multiplicity',buckets,'Gram dimension',m)
    # Signed integer dot products after conversion to Python objects have no overflow.
    M=10**5;lo,hi=412763,412764
    H=G.astype(object)*M;H[0,0]-=lo
    K=10**11
    T=np.rint(np.linalg.cholesky(H.astype(float)-np.eye(m)*.001)*K).astype(np.int64).astype(object)
    R=H*K*K-T@T.T
    margin=min(R[i,i]-sum(abs(R[i,j]) for j in range(m) if j!=i) for i in range(m))
    assert margin>0
    x=np.linalg.solve(G,np.eye(m)[0])
    y=np.rint(x/x[0]*10**9).astype(np.int64).astype(object)
    assert y[0]!=0 and M*(y@G.astype(object)@y)<hi*y[0]**2
    print('min E strictly between',lo/M,hi/M,'positive diagonal margin',margin)
if __name__=='__main__':verify()

