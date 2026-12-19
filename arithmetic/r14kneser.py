"""Rational checks of entropy slack and finite Johnson identities in r14kneser.md.
This does not check the asymptotic number theory. No external packages."""
from fractions import Fraction as F
from math import comb
from itertools import combinations

# For x>0 the 150-term atanh series bounds log x. The first omitted
# denominator times a geometric tail bounds the absolute error.
def logbox(x):
    assert x>0
    if x<F(1,3):
        k=0
        while x<1:
            x*=2;k+=1
        a,b=logbox(x);u,v=logbox(F(2))
        return a-k*v,b-k*u
    t=(x-1)/(x+1); z=t*t
    k=150
    mid=2*sum(t*z**j/(2*j+1) for j in range(k))
    err=2*abs(t)*z**k/(2*k+1)/(1-z)
    return mid-err,mid+err
def boxlogsum(terms):
    lo=hi=F(0)
    for x,w in terms:
        a,b=logbox(x)
        lo+=w*(a if w>=0 else b)
        hi+=w*(b if w>=0 else a)
    return lo,hi
def C(v,x,w=1):
    v=F(v);x=F(x)
    return [(v,w*v),(x,-w*x),(v-x,-w*(v-x))]
def stat(tag,I,b):
    lo,hi=I
    assert hi<F(b) and hi-lo<F(1,10**9), (tag,float(hi))
    print(tag, float(hi), '<', b)
def check_entropy():
    a=F('0.436')
    assert 2*(1-F('.42'))/(3-F('.42'))>a
    stat('gap at .436',boxlogsum([(1-2*a/3,3)]), '-1.03')
    for g in [0,F('.42')]:
        I=boxlogsum(C(1-g,a)+C(2,a)+C(3-g,1-g,-1))
        stat('strict entropy loss',I,'-.0005')
    b=F('.40')
    # concavity on (0,.4), with derivative log(4(.4-x)(2-x)).
    x=F('.2566')
    f=boxlogsum(C(b,x)+C(2,x)+C(2+b,b,-1)+[(2*x,2*x)])
    slope=logbox(4*(b-x)*(2-x))
    up=max(abs(t) for t in slope)*b
    assert f[1]+1-2*x+up<F('.091')
    print('medium collision tangent upper',float(f[1]+1-2*x+up))
    def test(g,x):
        return ((1-x)/(2-x))**3*(3-g-x)/(g-x)
    assert test(F('.42'),F('.2'))<F('.96')
    assert test(F('.60'),F('.2'))<1
    for x,u in [(F('.20'),'-.142'),(F('.59'),'-.321')]:
        I=boxlogsum(C(2-x,1-x,2)+[(F(2),-4)]+C(1,x)+C(F('2.4'),x)
                     +C(F('.6'),x,-1)+C(2,x,-1))
        stat('medium spectral exponent',I,u)
    stat('high spectral exponent',boxlogsum(C(F('1.41'),F('.41'),2)+[(F(2),-4)]),'-1.07')
def subsets(n,k):return [frozenset(s) for s in combinations(range(n),k)]
def falling(n,k):
    a=1
    for i in range(k):a*=n-i
    return a
def harmonic(s,j):
    v=1
    for i in range(j):
        v*=int(2*i in s)-int(2*i+1 in s)
    return v
def check_spectra():
    count=0
    for n in range(4,11):
        for k in range(1,n//2+1):
            for j in range(k+1):
                s=frozenset([2*i for i in range(j)]+list(range(2*j,k+j)))
                assert harmonic(s,j)==1
                for h in range(k+1):
                    num=sum(comb(len(s&t),h)*harmonic(t,j) for t in subsets(n,k))
                    den=comb(k,h)*comb(n-h,k-h)
                    assert F(num,den)==F(falling(h,j)*falling(n-k,j),
                                          falling(k,j)*falling(n-h,j))
                for l in range(max(j,1),n//2+1):
                    d0,d1=[sum(harmonic(t,j) for t in subsets(n,l) if len(s&t)==i)
                           for i in (0,1)]
                    assert d0==(-1)**j*comb(n-k-j,l-j)
                    assert d1*(n-k-l+1)==d0*(k*l-j*(n-j+1))
                    count+=1
    print(count,'finite spectral checks')
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    check_entropy();check_spectra()
