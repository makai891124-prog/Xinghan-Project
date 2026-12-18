"""Recreate exact integer experiments and rounded TikZ inputs (Python 3.10+)."""
from collections import Counter
from fractions import Fraction as Q
from math import comb, cos, sin, pi, sqrt
from pathlib import Path
import sys

def times(z, v):
    x,y=z
    a,b=v
    return x*a-y*b,x*b+y*a

def routes(m,n,distinct=False):
    p=[(1,0)]
    for _ in range(n):
        p.append(times(p[-1],(m,1)))
    r=Counter()
    for j in range(n+1):
        z=times(p[j],(p[n-j][0],-p[n-j][1]))
        r[z]+=comb(n,j)
    if m>=2: assert len(r)==n+1
    assert sum(r.values())==2**n
    return dict.fromkeys(r,1) if distinct else dict(r)

def spread(xs): return max(xs)-min(xs)
def fee(r,points):
    s=0
    for z,w in r.items():
        a,b=zip(*(times(z,v) for v in points))
        s+=w*(spread(a)+spread(b))
    return s

def price(r,*vs):
    return Q(fee(r,[(0,0),*vs]),fee(r,[(0,0),(1,0)]))

def four(m):
    return Q(m**4-6*m*m+1,(m*m+1)**2)

def plain(m,n,x,y):
    r=sum(comb(n,k)*max(abs(x+y)*(m+1)**k*(m-1)**(n-k),
                           abs(x-y)*(m-1)**k*(m+1)**(n-k)) for k in range(n+1))
    return r

def ball(m,n):
    r=routes(m,n)
    den=fee(r,[(0,0),(1,0)])
    vals=[]
    for j in range(360):
        a,b=cos(pi*j/180),sin(pi*j/180)
        t=sum(w*(abs(x*a-y*b)+abs(y*a+x*b)) for (x,y),w in r.items())
        vals.append(f'({a*den/t:.5f},{b*den/t:.5f})')
    return ' '.join(vals)

def data():
    tbl=[]
    rows=['m\tn\tbranches_diag\tdistinct_diag\ttriple\tplain_diag']
    for n in [0,1,2,3,4,8,16,32,64,128,256,512]:
        ds=[]
        for m in [0,1,2,3,10,50]:
            r=routes(m,n)
            a=price(r,(1,1))
            b=price(routes(m,n,True),(1,1))
            c=price(r,(3,0),(0,4))
            v=Q(plain(m,n,1,1),plain(m,n,1,0)) if m else None
            rows.append(f'{m}\t{n}\t{a}\t{b}\t{c}\t{v or "-"}')
            if m==1: assert a==(1 if n%2 else 2)
            if m==2: ds=[a,b,c,v]
            if m in (3,10,50): ds.append(a)
        if n in [0,1,2,4,8,16,32,64,128,256,512]:
            tbl.append(' & '.join([str(n)]+[f'{float(ds[j]):.5f}' for j in [0,1,4,5,6,2,3]])+r'\\')
    charts=[]
    for k,m,n in [('Even',1,8),('Odd',1,9),('Mixed',2,64)]:
        charts.append(r'\newcommand{\ball'+k+'}{'+ball(m,n)+'}')
    for k,m,n in [('Eight',1,8),('Nine',1,9),('Wide',2,24),('Many',2,100)]:
        pts=[]
        for (x,y),w in routes(m,n).items():
            h=(x*x+y*y)**.5
            pts.append(r'\fill[jade] ('+f'{x/h:.6f},{y/h:.6f}'+r') circle ('+f'{.015+.140*sqrt(w/2**n):.5f}'+');')
        charts.append(r'\newcommand{\dots'+k+'}{'+'\n'.join(pts)+'}')
    for m in [1,2,3,10,50]:
        for n in range(7):
            f=routes(m,n)
            a=sum(w*(x**4-6*x*x*y*y+y**4) for (x,y),w in f.items())
            assert Q(a, (2*(m*m+1)**2)**n)==four(m)**n
    seq=Q(1)
    for m in range(2,1002):
        seq*=four(m)
        if m in (2,3,4,11,101,1001): print('varying',m-1,'fourth mode',float(seq))
    for m in range(2,12):
        print('m',m,'mode 4',four(m),'n64',float(four(m)**64))
    print('\n'.join(tbl))
    return {'LaTeX/values.tex':r'\newcommand{\valuestable}{'+'\n'.join(tbl)+'}\n'+'\n'.join(charts)+'\n',
            'source/values.tsv':'\n'.join(rows)+'\n'}

if __name__=='__main__':
    root=Path(__file__).resolve().parents[1]
    for name,content in data().items():
        if '--write' in sys.argv: (root/name).write_text(content,encoding='utf8')
        else: assert (root/name).read_text(encoding='utf8')==content
    print('Integer sums, exact fractions and chart coordinates verified.')

