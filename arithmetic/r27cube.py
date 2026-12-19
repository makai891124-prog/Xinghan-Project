"""Rational primal and dual for overlapping four-prime faces with an extra conjunction."""
from pathlib import Path
from itertools import product,combinations
from math import prod,gcd
from fractions import Fraction as Q
import sys,json
N=8*10**15
U=((7,11),(13,17),(733,739),(1381,1399))
H=97
def faces():
 for x in product(*[(1,)+t for t in U]):
    T=[y for y in x if y>1]
    if T:yield tuple(T),tuple(T+[H]) if min(x[0:2])>1 else tuple(T)
def cols(t):
 return [s for k in range(len(t)+1) for s in combinations(sorted(t),k) if prod(s)**2<=N]
path=Path(__file__).with_suffix('.json')
def create():
 from r25find import certify
 from sympy import isprime,nextprime
 groups=[]
 for S,T in faces():
    d=prod(T);u=max(N//(3*d),200000)
    row=[]
    while len(row)<9:
        u=int(nextprime(u))
        assert 3*d*u<2*N
        if isprime(N-d*u):row.append((*T,u))
    groups.append(row)
 path.write_text(json.dumps(certify(groups,N,200000),separators=(',',':')),'utf8')
def verify():
 if not __debug__:raise RuntimeError('Run without -O')
 b=json.loads(path.read_bytes())
 pp={2}
 for p in sorted(map(int,b['proofs'])):
    a,fac=b['proofs'][str(p)]
    assert 1<a<p and all(int(q) in pp and 0<e<p for q,e in fac.items())
    assert prod(int(q)**e for q,e in fac.items())==p-1
    assert pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//int(q),p)-1,p)==1 for q in fac)
    pp.add(p)
 assert b['N']==N and b['U']**3==N
 assert prod(min(u) for u in U)**2>N and (H*733*1381)**2>N
 weights={():Q(1)};points=set();c={};mass=Q(0);energy=Q(0);contam=0
 for (S,T),rows in sorted(zip(faces(),b['groups'],strict=True),key=lambda z:len(z[0][0])):
    assert len(rows)==9
    C=cols(T)
    y=Q((-1)**(len(S)+1),2**len(S))
    f=y*Q(16,65)
    if len(S)<4:
        assert S in C
        weights[S]=f-sum(weights.get(t,0) for t in C)
    assert sum(weights.get(t,0) for t in C)==f
    assert (len(S)<4)==(prod(S)**2<=N)
    contam+=int(S!=T)
    for r in rows:
        l=N-prod(r)
        assert N<3*l<2*N and l in pp and set(r)<=pp and l not in points
        assert len(set(r))==len(r) and r[-1]**3>N and tuple(r[:-1])==T and max(T)**3<=N
        points.add(l)
        for t in C:c[t]=c.get(t,Q(0))+y
        mass+=y*y
        energy+=f*f
 assert all(v==0 for t,v in c.items() if t) and c[()]==9
 assert len(points)==720 and contam==36 and mass==Q(585,16)
 assert c[()]**2/mass==energy==Q(144,65)
 assert all(k==() or prod(k)**2<=N for k in weights)
 print('four-axis test N',N,'rows',len(points),'prime certificates',len(pp),'cells',len(b['groups']),'extra cells',contam,'columns incl constant',len(c),'min',energy)
if __name__=='__main__':
 if '--create' in sys.argv:create()
 verify()
