"""Outward integer enclosures of the two-sided sieve charges; no float branch."""
from fractions import Fraction as Q

U=10**6
P=10**18
d=36000
R=130400
H=241000
def ceil(a,b):return (a+b-1)//b
def lb(n,m):
    # log(n/m), scaled floor lower bound. z<=1/2.
    assert n>=m>0 and n<=3*m
    return 2*sum(P*pow(n-m,j)//(j*pow(n+m,j)) for j in range(1,60,2))
def ub(n,m):return lb(n,m)+62
def loss(t):
    return ceil(2*U*ub(t,t-2*d),t-d)
def integral(t,a,b,rev=False,upper=False):
    if b<=a:return 0
    v=d if rev else 0
    n=(b-v)*(t-d-a+v)
    m=(a-v)*(t-d-b+v)
    if upper:return ceil(2*U*ub(n,m),t-d)
    return 2*U*lb(n,m)//(t-d)
def row(x0,x1,v,w,L):
    # x in [x0,x1], the c or y variable in [v,w].
    t=U-x1-w
    T=U-x0-v
    a=max(ceil(T,3),L); b=min(t//2,H)
    e=max(ceil(T,3),T-H); f=min(t//2,t-L)
    a1,b1=max(a,e),min(b,f)
    g=integral(T,a,b)+integral(T,e,f)-integral(T,a1,b1,False,True)
    bad=loss(t)
    l=max(3*(w-R),w-d+6)
    # density log((3w-l)/l)/w decreasing in w
    dens=U*lb(3*w-l,l)//w
    left=(w-v)*dens*max(0,g-bad)//(P*U)
    a2=max(t//3,L); b2=min(ceil(T,2),H)
    big=integral(t,a2,b2,True,True)-integral(T,a2,b2)
    small=integral(T,a1,b1,True)-integral(t,a1,b1,False,True)
    right=ceil((w-v)*(bad+big-max(0,small)//2),v)
    return left,right
def check(x0,x1,h=30):
    L=500050-x0
    left=right=0
    for v in range(L,H,h):
        a,b=row(x0,x1,v,min(v+h,H),L)
        left+=a;right+=b
    return left,right,left-right

cuts=[321180,321380,321680,322180,323080,324600,327100,331100,333310]
def conditions():
    # All exponents and widths on the 10^6 scale.
    assert 2*P*Q(1,2)**61*Q(4,3)<2 and 2*30+2==62
    k=18100
    t=U-333310-R
    assert Q(d,2)*(1+Q(d*d,t*(t-2*d))) < k
    # Large singles.
    assert 333310-321180-10+Q(U,6)-321240//2>k
    assert 333310< Q(U,3)
    assert 3*230000>U-321180 and 2*297000<U-333310
    assert 321180+230000>U//2 and 297000<Q(U,3)-d
    # Reflection.
    h,m,g=18125,9054,45
    r=h-m
    assert 2*m>k+1 and h>2*m and 18110-5>k+1
    assert 2*(h-k-1)>g and 410*g>2*m
    assert 17000*5>84000 and 17000+2+410<20000
    for a in [43000,R]:
        W=Q(U,6)-a
        C=U//4+W/4
        assert 2*C-h>500006 and 2*C+h<500000+W-6
        assert C+m+h<333310 and C-m-h>165000
        assert 2*C-333310>165000 and 333310-C<84000
        assert 2*Q(U,3)+W/2-2*333310>0
        assert 2*Q(U,3)+W/2-2*(C+r)-3*h>0
        assert C-r>165000 and r*2>=18115
    # Costs, prime boxes, residual widths.
    for x0,x1 in zip(cuts,cuts[1:]):
        L=500050-x0
        assert (L-d+6)>3*43000
        assert 2*(U-x1-2*H)>H
        assert U-x0-2*L<2*L
        assert Q(2*(U-x0-L),3)<Q(U,3)
        assert Q(U-x1-H,3)>R
        assert H<321180
        assert H<Q(U,3)-d
    print('all reflection, log and crossing tests passed')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    conditions()
    for x0,x1 in zip(cuts,cuts[1:]):
        lo,hi,gap=check(x0,x1,80)
        print(x0,x1,lo,hi,gap)
        assert gap>10**15


