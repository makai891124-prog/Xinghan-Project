"""Integer primal/dual certificates for *all* allowed columns.
At z=1/2 scale every histogram by 2^floor(log_2 N).
Test the maximum threshold whose residual is necessarily nonzero.
Usage: python r14measure.py [--emit]"""
from math import gcd,isqrt
from fractions import Fraction as Q
import json,sys
from pathlib import Path
from functools import reduce
from array import array
from collections import Counter
cases=[23276,100000,1000000,4000000,10000000,16777216,67108864]
def build(hi):
    # Store one odd divisor. Zero means prime when the argument is odd >1.
    a=array('H',[0])*(hi//2+1)
    for p in range(3,isqrt(hi)+1,2):
        if not a[p//2]:
            a[p*p//2::p]=array('H',[p])*((len(a)-1-p*p//2)//p+1)
    return a
def rows(n,a):
    out={}
    for p in range(((n+2)//3)|1,2*n//3+1,2):
        if a[p//2]:continue
        v=n-p;A=1;rep=0
        while v>1:
            q=a[v//2] or v
            if q**3<=n:A*=q
            v//=q
            while v%q==0:
                rep+=1;v//=q
        if A>1:
            c=out.setdefault(A,[0,0,0])
            c[0]+=int(rep==0)
            c[1]+=1<<(n.bit_length()-1-rep)
            c[2]+=1
    return out
def columns(n,t,a):
    s=[1]
    while t>1:
        q=a[t//2] or t
        s+=[e*q for e in s if (e*q)**2<=n]
        t//=q
    return s
def combine(x,m,y,n):
    r={k:v*m for k,v in x.items()}
    for k,v in y.items():
        t=r.get(k,0)-n*v
        if t:r[k]=t
        else:r.pop(k,None)
    return r
def frac(q):return [q.numerator,q.denominator]
def certify(n,h,cost,a):
    basis={}
    conflict=None
    peak=0;first=[]
    for d,v in sorted(h.items(),key=lambda p:(-p[1],p[0])):
        if not v:break
        row=dict.fromkeys(columns(n,d,a),1)
        expr={d:1}
        while row:
            p=max(row)
            if p==1:
                conflict=(v,row[1],expr);break
            if p not in basis:
                basis[p]=(row,expr);break
            s,t=basis[p]
            m,r=s[p],row[p]
            row=combine(row,m,s,r);expr=combine(expr,m,t,r)
            g=reduce(gcd,row.values(),reduce(gcd,expr.values(),0))
            if g>1:
                row={k:z//g for k,z in row.items()}
                expr={k:z//g for k,z in expr.items()}
        if conflict:break
    w={1:Q(1)}
    for k in sorted(basis):
        s=basis[k][0]
        w[k]=-sum(w.get(i,0)*v for i,v in s.items())/Q(s[k])
    if conflict:
        peak,b,y=conflict
        lb=b*b/sum(Q(co*co*cost,h[k]) for k,co in y.items())
    else:b,y,lb=1,{},Q(0)
    return {'peak':frac(Q(peak,cost)),'weight':{str(k):frac(v) for k,v in sorted(w.items()) if v},
        'dual':{str(k):v for k,v in sorted(y.items())},'mass':b,'floor':frac(lb)}
def verify(n,h,cost,a,proof):
    w={int(k):Q(*v) for k,v in proof['weight'].items()}
    assert w[1]==1 and all(k>0 and k*k<=n for k in w)
    F=Q(*proof['peak'])*cost
    assert F.denominator==1
    actual=set()
    for d,x in h.items():
        if x>F:
            cs=columns(n,d,a)
            actual.update(cs)
            assert sum(w.get(k,0) for k in cs)==0
    # check each column separately, even if not used for a retained row
    for k in w:
        t=k
        while t>1:
            assert t%2
            q=a[t//2] or t
            assert not a[q//2] and q**3<=n
            t//=q
            assert t%q
    z=Counter()
    v=Q(0)
    if F:
        for k,co in proof['dual'].items():
            d=int(k)
            assert h[d]>=F
            for e in columns(n,d,a):z[e]+=co
            v+=Q(co*co*cost,h[d])
        assert {k:x for k,x in z.items() if x}=={1:proof['mass']}
        assert proof['mass']!=0 and Q(*proof['floor'])==proof['mass']**2/v
def run(emit=False):
    path=Path(__file__).with_name('r14measure.json')
    out=[]
    a=build(max(cases))
    src=[] if emit else json.loads(path.read_bytes())
    for i,n in enumerate(cases):
        R=rows(n,a)
        line={'N':n,'histograms':[]}
        for j,cost in enumerate([1,1<<(n.bit_length()-1),1]):
            h={k:v[j] for k,v in R.items()}
            C=certify(n,h,cost,a) if emit else src[i]['histograms'][j]
            verify(n,h,cost,a,C)
            if not emit:
                assert src[i]['N']==n
                assert C==certify(n,h,cost,a)
            line['histograms'].append(C)
        out.append(line)
        print(n,[(str(Q(*p['peak'])),'%.6f'%Q(*p['floor']),len(p['dual'])) for p in line['histograms']],flush=True)
    if emit:path.write_bytes((json.dumps(out,sort_keys=True)+'\n').encode())
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    run('--emit' in sys.argv)

