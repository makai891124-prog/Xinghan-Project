"""Reproduce the four-column witnesses, closure tests and the recursion.
All prices are integers or fractions. Plot coordinates alone use floats.
Run with --plots to recreate the two data files used by LaTeX."""
from itertools import product, combinations
from math import comb, sin,cos,pi
from fractions import Fraction
from pathlib import Path
import sys

def small():
    rows=list(product((0,1),repeat=4))
    bags=[[v for v in rows if v[0]==0 and sum(v)%2==k] for k in (0,1)]
    tests=[s for k in range(1,5) for s in combinations(range(4),k)]
    for bag in bags:
        def delta(s): return sum(len({q[x] for x in s})==2 for q in bag)
        def parity(s): return sum(sum(q[x] for x in s)%2 for q in bag)
        for s in tests:
            assert 4*sum(parity(t) for t in tests if len(t)%2==0 and set(t)<=set(s))==2**len(s)*delta(s)
            for u in tests:
                assert max(abs(delta(s+k)-delta(u+k)) for k in tests)==delta(s+u)-min(delta(s),delta(u))
        assert [delta(s) for s in tests[:-1]]==[0]*4+[2]*6+[3]*4
        h,g=(0,1),(2,3)
        print([''.join(map(str,q)) for q in bag],delta(h+g),delta(h+g)-min(delta(h),delta(g)),parity(h+g))
    for q in rows:
        x=z=s=0
        for v in q:
            s^=x*v
            x^=1-v
            z^=v
        assert x==z==sum(q)%2
        assert ((x,z,s)==(0,0,1))==(q[0]==q[2] and q[1]==q[3] and q[0]!=q[1])
    for k in (2,4,6,8):
        for v in product((0,1),repeat=k):
            assert sum(sum(a*b for a,b in zip(v,u))%2 for u in product((0,1),repeat=k)
                       if sum(u)%2==0)==2**(k-2)*(len(set(v))==2)

def mul(z,t):
    a,b=z
    c,d=t
    return a*c-b*d,a*d+b*c

def branches(n,m,dedup=False):
    # Coefficients of (m+i)^j (m-i)^(n-j), including multiplicities.
    p=[(1,0)]
    for j in range(n):p.append(mul(p[-1],(m,1)))
    for j in range(n+1):
        z=mul(p[j],(p[n-j][0],-p[n-j][1]))
        yield z,1 if dedup else comb(n,j)

def fee(points,n,m=2,dedup=False):
    total=0
    for z,w in branches(n,m,dedup):
        px,py=zip(*(mul(z,p) for p in points))
        total+=w*(max(px)-min(px)+max(py)-min(py))
    return total

def trial(n,m=2,dedup=False):
    d=fee([(0,0),(1,0)],n,m,dedup)
    f=lambda pts:Fraction(fee(pts,n,m,dedup),d)
    ans=f([(0,0),(1,1)])
    if m==1: assert ans==[2,1][n%2]
    assert f([(0,0),(3,0),(3,4),(0,4),(1,1)])==7
    return ans,f([(0,0),(3,4)]),f([(0,0),(3,0),(0,4)])

def plots():
    out=Path(__file__).resolve().parent.parent/'LaTeX'
    # Unit balls, generated from exact integer branch transformations.
    def polar(n):
        terms=list(branches(n,2))
        scale=fee([(0,0),(1,0)],n)
        pts=[]
        for j in range(241):
            a=2*pi*j/240
            x,y=cos(a),sin(a)
            r=scale/sum(w*(abs(u*x-v*y)+abs(v*x+u*y)) for (u,v),w in terms)
            pts.append(f'({r*x:.6f},{r*y:.6f})')
        return ' '.join(pts)
    with (out/'balls.tex').open('w',encoding='ascii') as f:
        for key,n in zip(('Start','Two','Late'),(0,2,32)):
            f.write('\\def\\ball'+key+'{'+polar(n)+'}\n')
    with (out/'numbers.tex').open('w',encoding='ascii') as f:
        f.write(r'\def\numberstable{'+'\n')
        for n in (0,1,2,4,8,16,32,64,128,256):
            a,b,c=trial(n)
            v=trial(n,2,True)[0]
            f.write(f'{n} & {float(a):.6f} & {float(v):.6f} & {float(b):.6f} & {float(c):.6f}'+r'\\'+'\n')

        f.write('}\n')
if __name__=="__main__":
    small()
    for n in range(9): trial(n,1)
    print('n / diagonal / distinct transformations / (3,4) / triangle')
    for n in (0,1,2,4,8,16,32,64,128,256):
        a,b,c=trial(n)
        assert c==(7+b)/2
        print(n,*(f'{float(v):.6f}' for v in [a,trial(n,2,True)[0],b,c]))
    if '--plots' in sys.argv: plots()
    print('PASS')

