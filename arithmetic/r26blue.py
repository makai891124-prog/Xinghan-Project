"""Exact verifier for 47 and 103 rows, no visible singleton, no repeated factors."""
from pathlib import Path
from fractions import Fraction
from itertools import combinations
from collections import Counter
from math import prod,gcd
import json,sys
def verify():
    if not __debug__: raise RuntimeError("Run without -O")
    data=json.loads(Path(__file__).with_name("r26blue.json").read_bytes())
    N,U=data['N'],data['U']
    assert N==8*10**15==U**3
    primes={2}
    for p in sorted(map(int,data["proofs"])):
        a,fac=data['proofs'][str(p)]
        assert p>2 and 1<a<p and all(int(q) in primes and 1<=e<p for q,e in fac.items())
        assert prod(int(q)**e for q,e in fac.items())==p-1
        assert pow(a,p-1,p)==1
        assert all(gcd(pow(a,(p-1)//int(q),p)-1,p)==1 for q in fac)
        primes.add(p)
    G,Q=data['groups']
    assert len(G)==47
    coeff=[2]+[-1]*7+[1]*3+[1,1,-1]*12
    used=set()
    A=[]
    aux=set()
    a,b,c,d,e=G[0]
    f=G[8][1]
    base={a,b,c,d,e,f}
    assert len(base)==6 and all(j**3<=N for j in base)
    assert all((i*j)**2<=N for i,j in combinations(base,2))
    assert all(prod(t)**2>N for t in combinations(base,3))
    assert all(set(t[:-1])==u and t[-1]**3>N for t,u in zip(G[1:11],[{a,b,d}]*2+[{a,e}]*2+[{b,e}]*2+[{c,e}]+[{e,f}]*3))
    weights={a:-3,b:-3,c:-4,d:-5,e:-3,f:-1,a*b:5,a*c:3,b*c:3,c*d:3,c*e:1}
    signatures=[(a,c)]*2+[(b,c)]*2+[(c,d)]*2+[(c,e)]+[(d,e)]*2+[(e,f)]*3
    for i,(l,r) in enumerate(signatures):
        x,y,h,k=G[13+3*i]
        assert x==l and y==r and len({h,k}-base-aux)==2
        assert G[11+3*i][:2]==[l,h] and G[12+3*i][:2]==[l,k]
        assert all(q**3<=N and (x*q)**2<=N<(y*q)**2 for q in (h,k)) and (h*k)**2>N
        assert all(G[r+3*i][-1]**3>N for r in (11,12))
        aux.update((h,k))
        weights[h]=weights[k]=-4-weights[x]
    for row in G:
        assert len(set(row))==len(row) and set(row)<=primes
        s=N-prod(row)
        assert N<=3*s<=2*N and s in primes and s not in used
        used.add(s)
        vis={j for j in row if j**3<=N}
        assert len(vis)>=2
        cols={prod(T) for k in range(1,len(vis)+1) for T in combinations(vis,k) if prod(T)**2<=N}
        assert cols-vis and all(prod(T)**2>N for T in combinations(vis,3))
        A.append(cols)
    S=set.union(*A)
    assert set(weights)<=S
    assert all(sum(u for u,row in zip(coeff,A) if j in row)==0 for j in S)
    z=[5+sum(weights.get(j,0) for j in row) for row in A]
    assert z==coeff
    assert sum(coeff)==10 and sum(u*u for u in coeff)==50
    assert Fraction(sum(coeff)**2,sum(u*u for u in coeff))==Fraction(sum(u*u for u in z),25)==2
    print("N",N,"rows",len(G),"columns",len(S),"axes",len(base|aux),"primes proved",len(primes),"energy exactly 2")
    assert len(Q)==103
    a,b,c=Q[0][:3]
    d,e,f,g=Q[9][2],Q[13][2],Q[15][2],Q[39][1]
    low={a,b,c,d,e,f,g}
    assert len(low)==7 and all(j**3<=N for j in low)
    assert all((i*j)**2<=N for i,j in combinations(low,2))
    assert all(prod(t)**2>N for t in combinations(low,3))
    labels=[{a,b,c}]*9+[{b,c,d}]*4+[{c,d,e}]*2+[{d,e,f}]*2+[{a,b}]*3+[{a,c}]*6+[{b,c}]*5+[{b,d}]*4+[{c,e}]*2+[{d,f}]*2+[{f,g}]
    assert len(labels)==40 and all(set(t[:-1])==u and t[-1]**3>N for t,u in zip(Q[:40],labels))
    wt={a:-18,b:-18,c:-17,d:-17,e:-16,f:-15,g:-3,
        a*b:12,a*c:11,b*c:11,b*d:11,c*d:12,c*e:9,d*e:11,d*f:8,e*f:11}
    steps=[(a,b)]*3+[(b,c)]*5+[(c,d)]*6+[(d,e)]*4+[(e,f)]*2+[(f,g)]
    V=set()
    for i,(l,r) in enumerate(steps):
        x,y,h,k=Q[42+3*i]
        assert x==l and y==r and len({h,k}-low-V)==2
        assert Q[40+3*i][:2]==[l,h] and Q[41+3*i][:2]==[l,k]
        assert all(q**3<=N and (x*q)**2<=N<(y*q)**2 for q in (h,k)) and (h*k)**2>N
        assert all(Q[r+3*i][-1]**3>N for r in (40,41))
        V.update((h,k))
        wt[h]=wt[k]=-18-wt[l]
    coeff2=[2]*9+[3]*8+[-3]*22+[3]+[3,3,-3]*21
    T=[]
    for row in Q:
        assert len(set(row))==len(row) and set(row)<=primes
        s=N-prod(row)
        assert N<=3*s<=2*N and s in primes and s not in used
        used.add(s)
        vis={j for j in row if j**3<=N}
        assert 2<=len(vis)<=4
        cols={prod(H) for k in range(1,len(vis)+1) for H in combinations(vis,k) if prod(H)**2<=N}
        assert cols-vis and all(prod(H)**2>N for H in combinations(vis,3))
        T.append(cols)
    C=set.union(*T)
    assert set(wt)<=C
    assert all(sum(u for u,row in zip(coeff2,T) if j in row)==0 for j in C)
    assert [21+sum(wt.get(j,0) for j in row) for row in T]==coeff2
    assert sum(coeff2)==42 and sum(u*u for u in coeff2)==882
    assert Fraction(sum(coeff2)**2,sum(u*u for u in coeff2))==Fraction(sum(u*u for u in coeff2),441)==2
    print("N",N,"rows",len(Q),"columns",len(C),"axes",len(low|V),"primes proved",len(primes),"energy exactly 2")
    if '--matrix' in sys.argv:
        import sympy as sp
        M=sp.Matrix([[int(j in t) for j in sorted(S)] for t in A])
        B=M[:,list(M.rref()[1])]
        o=sp.ones(47,1)
        z=o-B*(B.T*B).inv()*B.T*o
        assert B.cols==35 and z.dot(z)==2
        print("rank",B.cols,"orthogonal residual",z.dot(z))
        M=sp.Matrix([[int(j in t) for j in sorted(C)] for t in T])
        B=M[:,list(M.rref()[1])]
        o=sp.ones(103,1)
        z=o-B*(B.T*B).inv()*B.T*o
        assert B.cols==58 and z.dot(z)==2
        print("rank",B.cols,"orthogonal residual",z.dot(z))
if __name__=='__main__':verify()
