"""SymPy check of all rows and the r-fold exact optimum, independent of data order."""
from pathlib import Path
import json, sympy as s
from itertools import combinations
from math import prod
from collections import Counter
if not __debug__:raise RuntimeError("Run without -O")
f=json.loads(Path(__file__).with_name('r26tensorblue.json').read_bytes())
N=f['N'];assert N==8*10**15; G=f['groups'][0]
P=[N-prod(v) for v in G]
assert len(set(P))==len(P)==2000 and all(3*p>N and 3*p<2*N and s.isprime(p) for p in P)
assert all(s.factorint(N-p)==dict.fromkeys(v,1) for p,v in zip(P,G))
base={q:l for l,z in zip("ABCDE",f['boxes']) for q in z}
def shape(v):return ''.join(sorted(base.get(q,'h') for q in v if q**3<=N))
shapes=[shape(v) for v in G]
print(Counter(shapes))
assert len(set(base))==50 and all(q**3<=N and s.isprime(q) for q in base)
trips=['ABC','ABE','ACD','ACE','ADE']
supports={t:set() for t in trips}
for v,t in zip(G,shapes):
 if t in trips:
  supports[t].add(tuple(sorted([p for p in v if p**3<=N],key=base.get)))
for t,B in supports.items():
 assert len(B)==100 and all(len({(q[i],q[j]) for q in B})==100 for i,j in combinations(range(3),2))
assert not any((a,b,e) in supports["ABE"] and (a,c,e) in supports["ACE"] and (a,d,e) in supports["ADE"] for a,b,c in supports["ABC"] for u,v,d in supports["ACD"] if (u,v)==(a,c) for e in f['boxes'][-1])
t1=dict(zip("ABCDE",[-5,16,24,40,0]))
t2=dict(zip("AC AD AE BE CE DE AB BC CD".split(),[-6,0,0,-1,-2,3,-16,29,39]))
t3=dict(zip("ABC ABE ACD ACE ADE".split(),[1,1,3,2,-3]))
t2.update(dict(zip("Ah Bh Ch".split(),[2,1,3])))
t4=dict(zip("ABhh BChh CDhh".split(),[-2,-1,-3]))
vals=t2|t3|t4
y=[]; cols=Counter(); keys=set()
for v in G:
 w=29
 for k in range(1,len(v)+1):
    for z in combinations(v,k):
       if prod(z)**2>N or any(q**3>N for q in z):continue
       d=prod(z)
       sh=shape(z)
       keys.add(d)
       cols[d]+=vals[shape(v)]
       if k==1:w+=t1.get(sh,29)-29
       elif k==2:w+=t2[sh]+29-sum(t1.get(c,29) for c in sh)
       else:assert False
 assert vals[shape(v)]==w
 y.append(w)
assert not any(cols.values())
assert sum(y)==400 and sum(t*t for t in y)==11600
assert len(keys)==2150
print('cols',len(keys), 'N',N,'maxp',max(P),'minp',min(P))
M=s.Matrix([[1,1,-1,0,0],[1,-1,0,0,-1],[-1,0,1,-1,0],[-1,0,-1,0,-1],[-1,0,0,-1,-1]])
print(M.rank(),M.T.nullspace())
r=s.symbols('r')
c=4/(92+24/r)
wu={k:c*a for k,a in zip('AC AD AE BE CE DE'.split(),[-6,0,0,-1,-2,3])}
wu.update({k:2*s.Symbol(k[0])-3*c*a for k,a in zip('AB BC CD'.split(),[2,1,3])})
x=s.symbols('A B C D E')
eq=[1+sum(wu[i+j] for i,j in combinations(t,2))-sum(s.Symbol(i) for i in t)-c*t3[t]/r for t in t3]
sol=s.linsolve(eq+[x[-1]],x)
assert sol==s.FiniteSet(tuple(z/(23*r+6) for z in [-3*r-2,13*r+3,18*r+6,29*r+11,s.Integer(0)]))
print('attaining values',sol)
