"""Construct and verify a 128-row even-only block. Deterministic integer trial division."""
from pathlib import Path
from itertools import combinations,chain
from math import prod
from fractions import Fraction as Q
import sys,json
from r15end import isp,pr
N=10**12
x,y,z,t=31,181,191,193
L=[(x,),(y,),(z,),(t,),(x,y),(x,z),(x,t),(x,y,z),(x,z,t),(x,y,t),(y,z,t)]
C=[3,1,1,1,-2,-2,-2,1,1,1,-1]
def generate(a):
    d=prod(a)
    if len(a)==2:
        for u in pr:
            if u**3<=N:continue
            if d*u*u*3>2*N:break
            for v in range(u+2,2*N//(3*d*u)+1,2):
                if 3*d*u*v>=N and isp(v) and isp(N-d*u*v):yield [N-d*u*v,u,v]
    else:
        for v in range((N//(2*d))|1,2*N//(3*d)+1,2):
            p=N-d*v
            if isp(v) and isp(p):yield [p,v]
def cols(a):
    return [prod(b) for r in range(1,len(a)+1) for b in combinations(a,r) if prod(b)**2<=N]
def check(F):
    assert F['N']==N and F['labels']==[list(a) for a in L] and F['coeff']==C
    assert len(F['rows'])==len(L)==len(C)==11
    assert len(set(chain(*L)))==4
    hist={};seen=set();energy=0
    for a,c,rows in zip(L,C,F['rows']):
        assert len(rows)==8*abs(c)
        assert all(isp(q) and q**3<=N for q in a)
        for p,*h in rows:
            assert p not in seen and isp(p) and N<=3*p<=2*N
            assert len(a)+len(h) in (2,4) and len(set(h))==len(h)
            assert p+prod(a)*prod(h)==N and all(isp(q) and q**3>N for q in h)
            seen.add(p)
        f=Q(1)
        for d in cols(a):
            hist[d]=hist.get(d,0)+c
            f+=Q(-7 if d in (x,y,z,t) else 5 if d%x==0 else 4,8)
        assert f==Q(1 if c>0 else -1,8)
        energy+=len(rows)*f*f
    assert set(hist.values())=={0} and len(hist)==10 and sum(C)==2 and len(seen)==128
    assert energy==Q(4)/sum(Q(c*c,len(r)) for c,r in zip(C,F['rows']))==2
    print('even-only',N,'rows',len(seen),'exact energy',energy,'max before 128',Q(127,64))
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    f=Path(__file__).with_suffix('.json')
    if '--emit' in sys.argv:
        F={'N':N,'labels':[list(a) for a in L],'coeff':C,'rows':[]}
        for a,c in zip(L,C):
            g=generate(a)
            F['rows'].append([next(g) for _ in range(8*abs(c))])
        check(F)
        f.write_bytes((json.dumps(F,indent=1)+'\n').encode())
    else:check(json.loads(f.read_bytes()))
