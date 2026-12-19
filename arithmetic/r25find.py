"""Optional search for one exact comparison. All primality claims are certified separately."""
from itertools import combinations, permutations,product
from math import gcd,prod
from pathlib import Path
import sympy as sp
import json
def find(N,U):
    def box(a,b):
        return [int(p) for p in sp.primerange(U*a//1000+1,U*b//1000+1)]
    J=box(720,725);W=box(1020,1040)
    A=box(654,655);H=box(800,801)
    P=box(1001,1002);Q=box(1003,1004)
    def ok(t):
        return sp.isprime(N-prod(t))
    def first(x,L):
        return next((x+(v,) for v in L if ok(x+(v,))),None)
    xs={a:next(((a,p,q) for p,q in product(P,Q) if ok((a,p,q))),None) for a in A}
    def stars(h,skip):
        rows=[]
        for a in A:
            if a in skip or not xs[a]:continue
            for b,c in combinations([v for v in A if v!=a and v not in skip and xs[v] and ok((h,a,v))],2):
                yield (a,b,c)
    def twelve():
        for h,k in combinations(H,2):
            e=[(h,k,p) for p in P if ok((h,k,p))]
            if len(e)<2:continue
            for a,b,c in stars(h,()):
                rst=next(stars(k,(a,b,c)),None)
                if rst:
                    d,f,g=rst
                    return [xs[v] for v in (a,b,c,d,f,g)]+e[:2]+[(h,a,b),(h,a,c),(k,d,f),(k,d,g)]
    out=twelve()
    if not out:return
    R={a:first((a,a),W) for a in J}
    used=set()
    early=[]
    for a,b,c in combinations([j for j in J if R[j]],3):
        if {a,b,c}&used or not ok((a,b,c)):continue
        early+=[R[a],R[b],R[c],(a,b,c)];used.update([a,b,c])
        if len(early)==8:break
    if len(early)!=8:return
    rest=[]
    J1=[a for a in J if a not in used]
    for i in range(10):
        found=False
        for v in combinations(J1,3):
            if not ok(v):continue
            for u in combinations([j for j in J1 if j not in v],3):
                if not ok(u):continue
                for z in permutations(u):
                    e=[first((a,b),W) for a,b in zip(v,z)]
                    if all(e):
                        rest.extend([v,u,*e])
                        J1=[a for a in J1 if a not in v+u];found=True;break
                if found:break
            if found:break
        if not found:return
    return [early,out,rest]
def certify(groups,N,U):
    table={}
    def prove(p):
        if p==2 or p in table:return
        factors={int(a):int(b) for a,b in sp.factorint(p-1).items()}
        for q in factors:prove(q)
        a=2
        while pow(a,p-1,p)!=1 or any(gcd(pow(a,(p-1)//q,p)-1,p)!=1 for q in factors):
            a+=1
        table[p]=[a,factors]
    for g in groups:
        for t in g:
            for p in (*t,N-prod(t)):prove(p)
    return dict(N=N,U=U,groups=groups,proofs=table)
if __name__=='__main__':
    U=200000
    for j in range(16):
        N=U**3+4*j
        groups=find(N,U)
        if groups:
            data=certify(groups,N,U)
            print(N,[len(g) for g in groups],len(data['proofs']),groups[0],groups[1],flush=True)
            Path(__file__).with_name('r25large.json').write_text(json.dumps(data,indent=1)+'\n',encoding='ascii')
            break
    else:raise RuntimeError('No rows')
