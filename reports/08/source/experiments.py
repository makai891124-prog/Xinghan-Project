"""Independent finite tests, not a substitute for the proofs. Python 3.10+."""
from pathlib import Path
from itertools import product, combinations
from fractions import Fraction as R
from math import log,exp,sqrt,prod,gcd
import sys
root=Path(__file__).resolve().parents[1]
def grid(a,b,h):
    return (a,-b,b,a+h*b)
def mul(X,Y):
    a,b,c,d=X
    x,y,z,w=Y
    return (a*x+b*z,a*y+b*w,c*x+d*z,c*y+d*w)
def det(X):
    a,b,c,d=X
    return a*d-b*c
def cover(X,Y):
    cols=[v for a,b,c,d in (X,Y) for v in ((a,c),(b,d))]
    g=0
    for (a,c),(b,d) in combinations(cols,2): g=gcd(g,a*d-b*c)
    return g
def loads(m,h):
    X,Y=grid(m,1,h),grid(m,-1,h)
    a,b=abs(det(X)),abs(det(Y))
    d=cover(X,Y)
    assert (a,b)==(m*m+1+h*m,m*m+1-h*m)
    assert d==(2 if h==0 and m%2 else 1)
    return a,b,d
def labels(m,h,n,i,j):
    a,b,g=loads(m,h)
    return a**j*b**(n-i)//g**(j-i), a**j*b**(n-j)
def optimum(m,h,n,t,early=True):
    f=lambda i,j: labels(m,h,n,i,j)[0 if early else 1]
    prev=[0]+[None]*(n+1)
    for k in range(t):
        curr=[0]
        for end in range(1,n+2):
            curr.append(min(max(prev[start],f(start,end-1)) for start in range(end)
                            if prev[start] is not None))
        prev=curr
    return prev[-1]
def greedy(m,h,n,M):
    i=0
    cuts=[]
    while i<=n:
        j=i-1
        while j<n and labels(m,h,n,i,j+1)[0]<=M:j+=1
        if j<i:return n+2
        cuts.append((i,j))
        i=j+1
    return len(cuts)
for m,h in product(range(2,9),range(2)):
    X,Y=grid(m,1,h),grid(m,-1,h)
    for n in range(1,10):
        for u in product((X,Y),repeat=n):
            P=(1,0,0,1)
            for M in u:P=mul(M,P)
            assert abs(det(P))==prod(map(det,u))
        for t in range(1,n+2):
            K=optimum(m,h,n,t)
            assert greedy(m,h,n,K)<=t<greedy(m,h,n,K-1)
            if h==0:
                C,_,g=loads(m,0)
                assert K==C**n*(C//g)**(n//t)
        for i in range(n+1):
            Xi,Yi=(1,0,0,1),(1,0,0,1)
            for _ in range(i): Xi=mul(Xi,X)
            for _ in range(n-i): Yi=mul(Yi,Y)
            H=mul(Xi,Yi)
            for j in range(i,n+1):
                J=(1,0,0,1)
                for _ in range(j):J=mul(J,X)
                for _ in range(n-j):J=mul(J,Y)
                assert det(H)*det(J)//cover(H,J)==labels(m,h,n,i,j)[0]
def pk(n,p,q):
    mass={(1,1):R(1,2),(0,0):R(1,2)}
    for _ in range(n-1):
        acc={}
        for (last,k),w in mass.items():
            a=p if last else 1-q
            for b,r in ((1,a),(0,1-a)):
                acc[b,k+b]=acc.get((b,k+b),0)+w*r
        mass=acc
    return [mass.get((0,k),0)+mass.get((1,k),0) for k in range(n+1)]
for n,p in product(range(2,16),map(lambda j:R(j,8),range(9))):
    hist=pk(n,p,p)
    assert sum(hist)==1
    assert sum(k*w for k,w in enumerate(hist))==R(n,2)
    v=sum((k-R(n,2))**2*w for k,w in enumerate(hist))
    assert v==(n+2*sum((n-d)*(2*p-1)**d for d in range(1,n)))/4
    value=sum(7**k*3**(n-k)*w for k,w in enumerate(hist))
    assert (value>5**n)-(value<5**n)==(2*p>1)-(2*p<1)
G=list(product(range(2),repeat=2))
def project(x,i):return (x[0],x[1],(x[0]+x[1])%2)[i]
def size(b):
    return next(k for k in range(1,5) if any(all(len({project(x,i) for x in c})==2
               for i in range(b)) for c in combinations(G,k)))
assert size(2)==2 and size(3)==3
# Irredundance is weaker than minimum cardinality.
pair={(x,y):((x-2*y)%5,(x+2*y)%5) for x,y in product(range(5),repeat=2)}
assert len(set(pair.values()))==25
irred={(i,0) for i in range(1,5)} | {(0,i) for i in range(1,5)}
def enough(S):
    return all({r[j] for r in S}==set(range(5)) for j in range(2))
assert enough(irred) and len(irred)==8
assert all(not enough(irred-{r}) for r in irred)
assert enough({pair[i,0] for i in range(5)})
# Test critical direction weighting and chart multiplication independently.
tau=complex(.5,sqrt(3)/2)
x,y=2+tau,2-tau
p=abs(y)/abs(x)
for c,d in product(range(-3,4),repeat=2):
    assert abs((c+tau*d)*x-((2*c-d)+tau*(c+3*d)))<1e-12
    assert abs((c+tau*d)*y-((2*c+d)+tau*(-c+d)))<1e-12
for n in [2,6,12,32,96]:
    hist=pk(n,p,1)
    weights=[float(w)*abs(x)**i*abs(y)**(n-i) for i,w in enumerate(hist)]
    inner=weights[1:-1]
    assert max(inner)/min(inner)<1+1e-10
    for k in [2,4,6]:
        z,w=(x/abs(x))**k,(y/abs(y))**k
        angle=sum(a*z**i*w**(n-i) for i,a in enumerate(weights))/sum(weights)
        def signal(u,v):
            a,b=u,v
            for _ in range(n-1):
                a,b=u*(p*a+(1-p)*b),v*b
            return (a+b)/2
        assert abs(angle-signal(abs(x)*z,abs(y)*w)/signal(abs(x),abs(y)))<1e-10
eps=R(4,5)
law={(a,b,c,d):(1+eps*a*d*(b-c)/2)/16 for a,b,c,d in product((1,-1),repeat=4)}
assert sum(law.values())==1
post=lambda a,b,c,d:(law[a,b,c,d]+R(3,16))/4
assert sum(max(post(a,b,c,d) for d in [1,-1]) for a,b,c in product((1,-1),repeat=3))==R(1,2)+eps/16
for a,b,c in product((1,-1),repeat=3):
    assert sum(8*d*post(a,b,c,d) for d in [1,-1])==eps*a*(b-c)/8
def threshold(t,m=2):
    C=m*m+1
    a,b=(1+m/C)**t,(1-m/C)**t
    return (1-a*b)/(a+b-2*a*b)
def growth(t,p,m=2):
    C=m*m+1
    x,y=(C+m)**t,(C-m)**t
    return ((p*(x+y)+sqrt(p*p*(x-y)**2+4*(1-p)**2*x*y))/2)**(1/t)
for j in range(1,201):
    t=j/20
    assert abs(growth(t,threshold(t))-5)<1e-10
    assert threshold(t)>threshold(t+0.01)
for t in [.5,1,2,4]:print('theta, p*',t,threshold(t))
for n in [2,4,6]:
    print('n, K(J), K(H)',n,[[optimum(2,h,n,t) for t in range(1,n+2)] for h in (0,1)])
for m in [2,3,4]:
    print('m and costs',m,labels(m,0,1,0,1),labels(m,1,1,0,1))
print('Growth p=.55',growth(.5,.55),growth(1,.55))
rows=['% Generated from source/experiments.py',r'\def\phasecurve{(0,1) '+ ' '.join('(%g,%.8f)'%(j/20,threshold(j/20)) for j in range(1,121))+'}']
for p,name in [(R(1,4),'Anti'),(R(3,4),'Stay'),(R(1,2),'Fair')]:
    values=pk(12,p,p)
    rows.append(r'\def\mass'+name+'{'+ ' '.join('(%d,%.7f)'%(k,float(y)) for k,y in enumerate(values))+'}')
    print('n=12, p=',p,'mass all +',float(values[-1]))
for n in [2,4,8]:
    print('endpoint means n=',n,[float(sum(7**k*3**(n-k)*w for k,w in enumerate(pk(n,p,p)))) for p in (R(1,4),R(1,2),R(3,4))])
out='\n'.join(rows)+'\n'
f=root/'LaTeX/values.tex'
if '--write' in sys.argv:f.write_text(out,encoding='utf8')
assert f.read_text(encoding='utf-8-sig')==out
print('PASS integer lattices, parity, block intervals, optimal partitions, irredundance, triangular chart, critical modes, finite Markov probabilities, variance, prediction and growth thresholds.')
