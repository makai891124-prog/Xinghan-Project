"""Build cap-one seven-row certificates, one pure Omega=3 and one pure Omega=4.
All prime acceptances below have an exact elementary proof by trial division
or by induction with Lucas' criterion using a full factorization of n-1.
A Fermat test on its own is used only for candidate pruning.
"""
from math import prod, isqrt
from functools import lru_cache
from itertools import combinations
from collections import Counter
import json

def maybe(x):
    return x==2 or (x%2 and x>=3 and pow(2,x-1,x)==1)

@lru_cache(None)
def prime(x):
    if x<=100000:
        return x>=2 and all(x%d for d in range(2,isqrt(x)+1))
    if not maybe(x):
        return False
    fs=[]
    m=x-1
    d=2
    while d*d<=m:
        if m%d==0:
            assert prime(d)
            fs.append(d)
            while m%d==0:
                m//=d
            if m>1 and maybe(m) and prime(m):
                break
        d+=1 if d==2 else 2
    if m>1:
        assert prime(m)
        fs.append(m)
    return any(pow(a,x-1,x)==1 and all(pow(a,(x-1)//q,x)!=1 for q in fs)
               for a in range(2,100))

def verify(n,j,kites,omega):
    charges=Counter()
    used=set()
    for K in kites:
        a,b,c,t=K['abcd']
        T=[{a,b,c},{t,a},{t,b},{t,c},{t,a,b},{t,a,c},{t,b,c}]
        assert len({a,b,c,t})==4 and (a*b*c)**2>n and all((t*x)**2>n for x in [a,b,c])
        assert len(K['rows'])==7
        for A,(p,F),v in zip(T,K['rows'],[1,1,1,1,-1,-1,-1]):
            assert p not in used and prime(p) and n<=p*j<=(j-1)*n
            assert len(F)==omega and prod(F)==n-p and all(prime(q) for q in F)
            assert A=={q for q in F if q**3<=n}
            used.add(p)
            for k in range(4):
                for B in combinations(sorted(A),k):
                    if prod(B)**2<=n:
                        charges[tuple(B)]+=v
    assert charges.pop(())==len(kites) and not any(charges.values())
    assert len(kites)**2>=2*len(used)
    return dict(N=n,j=j,Omega=omega,mass=len(kites),power=len(used),
        observable_columns=len(charges),certificates=kites)

def search(n,j,omega,low,mark,cube):
    used=set()
    found=[]
    def row(*F):
        p=n-prod(F)
        if n<=p*j<=(j-1)*n and p not in used and maybe(p):
            return [p,list(F)]
    def pair(t,a):
        if omega==4:
            return row(t,a,a,a)
        for u in range(max(cube+1,(n+j*t*a-1)//(j*t*a)),(j-1)*n//(j*t*a)+1):
            if prime(u) and (r:=row(t,a,u)):
                return r
    def link(t,a,b):
        if omega==3:
            return row(t,a,b)
        return row(t,a,a,b) or row(t,a,b,b)
    def base(a,b,c):
        if omega==3:
            return row(a,b,c)
        return row(a,a,b,c) or row(a,b,b,c) or row(a,b,c,c)
    P=[a for a in range(*low) if prime(a)]
    for t in range(*mark):
        if not prime(t):continue
        Q={a:r for a in P if (t*a)**2>n and (r:=pair(t,a))}
        pairs={(a,b):r for a,b in combinations(Q,2) if (r:=link(t,a,b))}
        for a,b,c in combinations(Q,3):
            if (a,b) not in pairs or (a,c) not in pairs or (b,c) not in pairs:continue
            bc=base(a,b,c)
            if not bc:continue
            R=[bc,Q[a],Q[b],Q[c],pairs[a,b],pairs[a,c],pairs[b,c]]
            if len({p for p,_ in R}-used)!=7 or not all(prime(p) for p,_ in R):continue
            used.update(p for p,_ in R)
            found.append(dict(abcd=[a,b,c,t],rows=R))
            if len(found)==14:
                return verify(n,j,found,omega)
            break
    raise ValueError((n,j,omega,len(found)))

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Assertions are required")
    print(json.dumps([search(10**12,16,3,(5100,6200),(8500,10000),10000),
        search(10**16+80,16,4,(4800,9800),(11000,21500),0)],separators=(',',':')))
