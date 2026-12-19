"""Search proposals with numpy, rebuild each answer in rational arithmetic.
The independent verifier does not use numpy or any floating point numbers."""
import sys,math,json
from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
from collections import defaultdict
from r12cover import primes
import numpy as np

def choose(sets,cap,n,tries):
    axes=sorted({t for s in sets for k in range(1,len(s)+1) for t in combinations(s,k) if math.prod(t)**2<=n})
    G=np.array([[1]+[int(set(d)<=set(s)) for d in axes] for s in sets],float)
    start=np.minimum(13,np.array(cap))
    rng=np.random.default_rng(n)
    def get(c):
        P=np.linalg.pinv(G.T@(G*c[:,None]),hermitian=True)
        return P[:,0],((G@P)*G).sum(axis=1)
    best=1000; out=None
    for i in range(tries):
        m=start.copy()
        while True:
            z,r=get(m)
            gain=np.where((m>0)&(r<1-1e-7),(G@z)**2/np.maximum(1-r,1e-7),1e8)
            gain[(m>0)&(abs(G@z)<1e-7)]=0.
            if i and sum(m)>35:gain*=rng.random(len(m))**(i%5+1)+.10
            if i and sum(m)<=35:gain*=rng.random(len(m))*.20+1
            k=np.argmin(gain)
            if sum(m)<=35 and gain[k]>.3:break
            if z[0]>.5000001:break
            if m.sum()<best:
                out=m.copy();best=m.sum()
            m[k]-=1
        if best<=18:break
    return out,G

def rational(m,G):
    B=G.astype(int).tolist()
    d=len(B[0])
    M=[[F(sum(int(c)*r[i]*r[j] for c,r in zip(m,B))) for j in range(d)]+[F(int(i==0))] for i in range(d)]
    piv=[]
    for j in range(d):
        a=len(piv)
        k=next((k for k in range(a,d) if M[k][j]),None)
        if k is None: continue
        piv.append(j)
        M[k],M[a]=M[a],M[k]
        M[a]=[x/M[a][j] for x in M[a]]
        for k in range(d):
            if k!=a and M[k][j]:M[k]=[x-M[k][j]*y for x,y in zip(M[k],M[a])]
    assert all(not M[k][-1] for k in range(len(piv),d))
    return [sum(M[k][-1]*r[j] for k,j in enumerate(piv)) for r in B]

def solve(tries=8):
    ps=primes(30000)
    res=[]
    for n in map(int,Path(__file__).with_name('r12left.txt').read_text().split()):
        S=defaultdict(list)
        for p in ps:
            if n<=3*p<=2*n:
                T=tuple(x for x in ps[:11] if x**3<=n and (n-p)%x==0)
                if T:S[T].append(p)
        m,G=choose(list(S),list(map(len,S.values())),n,tries)
        z=rational(m,G)
        rows=[[p,str(u)] for T,k,u in zip(S,m,z) for p in S[T][:k] if u]
        assert sum(F(a) for p,a in rows)==1 and sum(F(a)**2 for p,a in rows)<=F(1,2)
        print(n,len(rows),file=sys.stderr,flush=True)
        res.append([n,rows])
    return res
if __name__=='__main__':
    print(json.dumps(solve(*map(int,sys.argv[1:])),indent=2))
