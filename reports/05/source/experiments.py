"""Reproduce the diagrams, tables and exact correlated-branch checks in report five.
Only Python 3.10+ standard library is required. Indices of rounds in the paper start at 1."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from decimal import Decimal as D, getcontext
from math import isqrt, log2
import sys
getcontext().prec=55

def four(m):
    return Q(m**4-6*m*m+1,(m*m+1)**2)
def decimal(q):
    return D(q.numerator)/D(q.denominator)
def turn(z): return -z[1],z[0]
def plain(z): return z[1],z[0]
def step(x,m,s):
    a,b=x
    return m*a-s*b,m*b+s*a
def pair(z,T):
    a,b=T(z)
    return z[0]+a,z[1]+b

def trace(z,contexts):
    return tuple(z[0]+a==z[1]+b==0 for a,b in contexts)

def images():
    sites=list(product(range(8),repeat=2))
    out=[]
    for name,T,total in [('Actual',turn,64),('Mirror',plain,15)]:
        a=[pair(z,T) for z in sites]
        ctx=[(-x,-y) for x,y in a]
        assert len(set(a))==len({trace(z,ctx) for z in a})==total
        pts=[]
        for x,y in sorted(set(a)):
            cnt=a.count((x,y))
            pts.append(r'\fill['+('jade' if T is turn else 'rust')+f'] ({x},{y}) circle ({.18+.066*cnt:.3f});')
        out.append(r'\newcommand{\points'+name+'}{'+'\n'.join(pts)+'}')
        print(name,'counts',total,'multiplicities',sorted(a.count(z) for z in set(a)))
    return '\n'.join(out)

def correlation():
    rows=[]
    for k in range(7):
        for odd in (0,1):
            costs=[0,0]
            signs=[]
            for w in product([1,-1],repeat=k+odd):
                s=sum(([a,-a] for a in w[:k]),[]) + (list(w[-1:]) if odd else [])
                signs.append(s)
                for i,x in enumerate([(1,0),(1,1)]):
                    z=x
                    for t in s: z=step(z,2,t)
                    costs[i]+=sum(map(abs,z))
            for j in range(2*k+odd): assert sum(w[j] for w in signs)==0
            ratio=Q(costs[1],costs[0])
            assert ratio==(Q(4,3) if odd else 2)
            rows.append(f'{2*k+odd}\t{ratio}')
    return 'round\tdiagonal_ratio\n'+'\n'.join(rows)+'\n'

def clock():
    rows=['n\tm_slow\tm_fast\tamplitude_slow\tamplitude_fast\tenergy_slow\tenergy_fast']
    a,b=D(1),D(1)
    ea,eb=D(0),D(0)
    sa=['(0,1)']; sb=['(0,1)']; table=[]
    for j in range(1,4097):
        x,y=9+isqrt(j-1),8+j
        a*=decimal(four(x))
        b*=decimal(four(y))
        ea+=D(1)/(4*x*x)
        eb+=D(1)/(4*y*y)
        if j<100 or j%20==0 or j==4096:
            sa.append(f'({log2(j+1):.6f},{a:.10f})')
            sb.append(f'({log2(j+1):.6f},{b:.10f})')
        if j in (1,4,16,64,256,1024,4096):
            aa=f'{a:.8f}' if a>=D('1e-8') else rf'\({a.scaleb(-a.adjusted()):.2f}\times10^{{{a.adjusted()}}}\)'
            table.append(f'{j}&{x}&{y}&{aa}&{b:.8f}'+r'\\')
            print(table[-1])
        if j<=128 or j%32==0:
            rows.append(f'{j}\t{x}\t{y}\t{a:.18g}\t{b:.18g}\t{ea:.18g}\t{eb:.18g}')
    return '\n'.join(rows)+'\n',r'\newcommand{\slow}{'+' '.join(sa)+'}\n'+r'\newcommand{\fast}{'+' '.join(sb)+'}\n'+r'\newcommand{\clockrows}{'+'\n'.join(table)+'}\n'

def diffusion():
    # Second harmonic. n/M^2 = 1/4.
    q=[]
    for m in (2,4,8,16,32,64):
        n=m*m//4
        v=decimal(Q(m*m-1,m*m+1)**n)
        q.append(f'{m}&{n}&{v:.9f}&{abs(v-(-D(1)/2).exp()):.9f}'+r'\\')
    print('Second harmonic',q)
    return r'\newcommand{\diffrows}{'+'\n'.join(q)+'}\n'

def generated():
    t,tex=clock()
    return {'LaTeX/values.tex':images()+'\n'+tex+diffusion(),
            'source/clock.tsv':t,'source/blocks.tsv':correlation()}

if __name__=='__main__':
    base=Path(__file__).resolve().parents[1]
    for name,data in generated().items():
        if '--write' in sys.argv: (base/name).write_text(data,encoding='utf-8')
        else: assert (base/name).read_text(encoding='utf-8')==data, name
    print('PASS: count tables, correlated histories, multiplier curves, diffusion samples.')


