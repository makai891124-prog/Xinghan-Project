"""Independent exact verifier of sparse triple tensors."""
from pathlib import Path
from fractions import Fraction
from itertools import combinations
from collections import Counter
from math import prod,gcd
import json,sys
def verify():
    if not __debug__: raise RuntimeError("Run without -O")
    data=json.loads(Path(__file__).with_name("r26tensorblue.json").read_bytes())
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
    G,=data['groups']
    A,B,C,D,E=data['boxes']
    m=10
    assert len(G)==2000 and all(len(z)==m for z in data['boxes'])
    low=set(A+B+C+D+E)
    assert len(low)==50 and low<=primes and max(low)<=U
    S=[]
    for i,j,k,d,w in [(A,B,C,0,1),(A,B,E,0,1),(A,C,D,0,3),(A,C,E,0,2),(A,D,E,-1,-3)]:
        T=[(u,v,(u+v+d)%m) for u in range(m) for v in range(m)]
        for l,r in combinations(range(3),2):assert len({(t[l],t[r]) for t in T})==m*m
        S.extend([(w,{i[u],j[v],k[t]}) for u,v,t in T])
    for i,j,w in [(A,C,-6),(A,D,0),(A,E,0),(B,E,-1),(C,E,-2),(D,E,3)]:
        S.extend((w,{a,b}) for a in i for b in j)
    aux=set()
    for i,j,w in [(A,B,2),(B,C,1),(C,D,3)]:
        for a in i:
            for b in j:
                x,y,h,k=G[len(S)+2]
                assert (x,y)==(a,b) and len({h,k}-low-aux)==2
                aux.update((h,k))
                assert (h*k)**2>N and all((a*q)**2<=N<(b*q)**2 for q in (h,k))
                S.extend([(w,{a,h}),(w,{a,k}),(-w,{a,b,h,k})])
    assert len(S)==len(G)
    values={q:x for P,x in zip((A,B,C,D,E),(-5,16,24,40,0)) for q in P}
    wtd={q:t-29 for q,t in values.items()}
    for i,j,t in [(A,C,-6),(A,D,0),(A,E,0),(B,E,-1),(C,E,-2),(D,E,3),(A,B,-16),(B,C,29),(C,D,39)]:
        for a in i:
            for b in j:wtd[a*b]=t+29-values[a]-values[b]
    for w,L in S:
        if len(L)==2 and L&aux:
            a,=L-aux
            wtd[prod(L)]=w-values[a]
    moments=Counter();used=set()
    for row,(w,L) in zip(G,S):
        assert set(row)<=primes and len(set(row))==len(row)
        p=N-prod(row)
        assert p not in used and N<=3*p<=2*N and p in primes
        used.add(p)
        assert L=={q for q in row if q<=U}
        hit=29
        for k in range(1,len(L)+1):
            for c in combinations(L,k):
                d=prod(c)
                if d*d<=N:
                    assert k<=2
                    moments[d]+=w
                    hit+=wtd.get(d,0)
                elif k==2 and c[0] in low and c[1] in low:raise AssertionError()
        assert hit==w
    assert all(v==0 for v in moments.values())
    assert not any((u+v)%m==x and (u+v)%m==z and (u+x)%m==y and (u+x)%m==z and (u+y-1)%m==z
        for u in range(m) for v in range(m) for x in range(m) for y in range(m) for z in range(m))
    h=sum(w for w,L in S);k=sum(w*w for w,L in S)
    assert (h,k)==(400,11600)
    print('N',N,'primes',len(primes),'rows',len(G),'used',sum(w!=0 for w,L in S),'exact energy',Fraction(h*h,k))
if __name__=='__main__':verify()
