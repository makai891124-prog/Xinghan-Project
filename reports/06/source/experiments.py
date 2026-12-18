"""Exact finite checks for report 6, plus explicitly floating angle samples.
Run normally to verify shipped tables. Use --write only to regenerate them."""
from fractions import Fraction as F
from itertools import product
from math import cos,sin,pi,sqrt,fsum
from pathlib import Path
import sys
root=Path(__file__).resolve().parents[1]
out={}
def save(name,records):
    out['source/'+name+'.tsv']=''.join('\t'.join(map(str,r))+'\n' for r in records)
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sc(c,x): return tuple(c*a for a in x)
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def mv(M,x): return tuple(dot(w,x) for w in M)
def mm(M,N): return tuple(tuple(dot(x,y) for y in zip(*N)) for x in M)
def sm(c,M): return tuple(sc(c,x) for x in M)
def am(M,N): return tuple(add(x,y) for x,y in zip(M,N))
def tr(M): return M[0][0]+M[1][1]
def det(M): return M[0][0]*M[1][1]-M[1][0]*M[0][1]
def pm(*xs): return tuple(xs)+tuple(sc(-1,x) for x in xs)
def expect(row,X):
    return tuple(sum(t*x[j] for t,x in zip(row,X)) for j in (0,1))
e=(1,0)
f=(0,1)
g=(1,1)
I=(e,f)
R=((0,-1),(1,0))
A=((2,1),(1,1))
Ai=((1,-1),(-1,2))
C=mm(mm(A,R),Ai)
D=mm(mm(Ai,R),A)
U=((1,1),(0,1))
W=mm(mm(U,R),((1,-1),(0,1)))
assert C==((3,-5),(2,-3)) and D==((-3,-2),(5,3))
assert am(C,D)==sm(7,R)
assert tr(mm(R,W))==-3 and det(am(R,W))==5
def index(x,J):
    return abs(det((x,mv(J,x))))
X=pm(e,f,g)
tables=[['cycle','x1','x2','y1','y2','count_out_of_12']]
for name,J in [('R',R),('W',W)]:
    units={x for x in X if index(x,J)==1}
    assert len(units)==4
    step={x:mv(J,x) if x in units else x for x in X}
    assert set(step.values())==set(X)
    for x,y in product(X,repeat=2):
        tables.append((name,*x,*y,1+6*int(y==step[x])))
    assert all(sum(1+6*int(y==step[x]) for x in X)==12 for y in X)
save('cycles',tables)

X8=pm(e,f,*A)
Z=mm(Ai,R)
def pair(x,y):
    return F(1+F(dot(y,mv(Z,x)),32),8)
for x in X8:
    row=[pair(x,y) for y in X8]
    back=[pair(y,x) for y in X8]
    assert min(row)>0 and sum(row)==sum(back)==1
    assert expect(row,X8)==sc(F(3,128),mv(R,x))
    assert expect(back,X8)==sc(F(-3,128),mv(C,x))
assert index(e,R)==1 and index(e,C)==2
save('reverse',[('x1','x2','y1','y2','P(y|x)','P_reverse(y|x)')]+
    [(*x,*y,pair(x,y),pair(y,x)) for x,y in product(X8,repeat=2)])

def block(x,y,z):
    return (1+F(dot(y,mv(Z,x))+dot(z,mv(mm(Ai,C),x)),128))/512
assert min(block(*t) for t in product(X8,repeat=3))>0
for x,y in product(X8,repeat=2):
    assert sum(block(z,x,y) for z in X8)==F(1,64)
for x in X8:
    r=[sum(block(x,y,z) for z in X8)*8 for y in X8]
    t=[sum(block(x,z,y) for z in X8)*8 for y in X8]
    assert sum(r)==sum(t)==1
    assert sc(F(1,3),expect(r,X8))==sc(F(1,512),mv(R,x))
    assert sc(F(1,3),expect(t,X8))==sc(F(1,512),mv(C,x))

X12=pm(e,f,*A,*Ai)
G=pm(e,*A)
assert len(set(X12))==12 and len(set(G))==6
M=sm(F(7,2),R)
def joint(r,x):
    return (1+F(1,128)*dot(x,mv(M,r)))/144
def trans(r,x,y):
    return (1+F(1,128)*dot(y,mv(C if r in G else D,x)))/12
assert sum(joint(r,x) for r,x in product(X12,repeat=2))==1
assert min(joint(r,x) for r,x in product(X12,repeat=2))>0
records=[('r1','r2','x1','x2','y1','y2','joint(r,x)','P(y|r,x)','bit')]
for r,x in product(X12,repeat=2):
    row=[trans(r,x,y) for y in X12]
    assert sum(row)==1 and min(row)>0
    assert expect(row,X12)==sc(F(1,96),mv(C if r in G else D,x))
    for y in X12: records.append((*r,*x,*y,joint(r,x),trans(r,x,y),int(r in G)))
for x,y in product(X12,repeat=2):
    assert sum(joint(r,x)*trans(r,x,y) for r in X12)==joint(x,y)
for x in X12:
    assert sum(joint(r,x) for r in G)==F(1,24)
    assert expect([12*joint(x,y) for y in X12],X12)==sc(F(7,192),mv(R,x))
save('memory',records)
print("PASS exact transition counts, reversed kernel, two lags, conditional responses and stationarity.")

def cloud(n,r):
    return [complex(round(r*cos(pi*j/n)),round(r*sin(pi*j/n))) for j in range(n)]
def expcase(zs,ws):
    assert all(z!=0 for z in zs) and abs(fsum(ws)-1)<1e-12
    L=fsum(w*abs(z) for z,w in zip(zs,ws))
    def mode(k,weighted):
        return abs(sum(w*(z/abs(z))**k*(abs(z)/L if weighted else 1) for z,w in zip(zs,ws)))
    def cost(x):
        return fsum(w*(abs((z*x).real)+2*abs((z*x).imag)+1) for z,w in zip(zs,ws))
    return (L,mode(2,False),mode(2,True),mode(4,True),cost(1j)/cost(1))
tab=[('n','case','L','raw2','weighted2','weighted4','vertical_ratio')]
chart=[]
for n in (4,8,16,32,64,128,256,512,1024):
    good=expcase([1]+cloud(n,n**3),[1-1/n]+[1/n**2]*n)
    bad=expcase([n**3]+cloud(n,n),[1/n]+[(1-1/n)/n]*n)
    for case,values in [('rare_rotations',good),('rare_axis',bad)]:
        tab.append((n,case,*(format(x,'.9f') for x in values)))
    if n in [4,8,16,64,256,1024]:
        chart.append(f'{n}&{good[1]:.5f}&{good[2]:.5f}&{good[-1]:.5f}&{bad[2]:.5f}&{bad[-1]:.5f}'+r'\\')
save('paths',tab)
out['LaTeX/values.tex']=r'\newcommand{\pathrows}{'+'\n'.join(chart)+'}\n'
for name,data in out.items():
    p=root/name
    if '--write' in sys.argv: p.write_text(data,encoding='utf-8')
    else: assert p.read_text(encoding='utf-8')==data, name
print("PASS finite histories and displayed tables.")

