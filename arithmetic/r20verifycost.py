"""Recheck the 2,000 Maynard boxes, explicit gain and 8 integral blocks."""
from fractions import Fraction as Q
from decimal import Decimal as D, getcontext
from r20cost import cuts,check,U,P

def extra():
    # All exponents in millionths unless divided explicitly.
    for t in range(67500,70000,25):
        for u in range(44500,45000,25):
            T=t+30;V=u+30
            assert 28000<V<45100
            assert 108400-V<T and 5*T<486000-3*V
            assert 500600-t-u<=500700-T-V-40
            assert 500700-T-V>0
    xi=Q(2,10**10)
    l=Q(1,3)-3*xi
    assert (l-Q(70,1000)-Q(45,1000))/Q(45,1000)>4
    assert (Q(1,3)+Q(6,10000)-Q(675,10000)-Q(445,10000))/Q(445,10000)<5
    assert (l-Q(7,100))/Q(7,100)>3
    assert l/2-xi>Q(16,100)
    assert (l-Q(1,6)-xi)/Q(4,100)>3
    # Bound logarithms by the first 20 odd terms and a geometric tail.
    def log(x):
        z=(x-1)/(x+1)
        assert 0<=z<=Q(1,2)
        lo=2*sum(z**j/j for j in range(1,40,2))
        return lo,lo+2*z**41/(1-z*z)
    h=sum(Q(1,k) for k in range(1,101))
    assert h-6*log(Q(2))[1]-log(Q(101,64))[1]>log(Q(177,100))[1]
    assert h-6*log(Q(2))[0]-log(Q(100,64))[0]<log(Q(2))[0]
    assert Q(177,200)*(1+2*log(Q(3,2))[0]-Q(2,3))>Q(101,100)
    gain=Q(25,10000)*Q(5,10000)*Q(2,1000)*Q(6,10000)/(Q(70,1000)*Q(45,1000)**3)
    cost=4*Q(7,2)*xi/(3*Q(4,100)*Q(16,100))
    assert gain>Q(235,10**9)>730*xi>cost
    print("Maynard boxes 2000; gain",gain,"cost",cost,"margin",gain-cost)
def decimal_check():
    # Independent midpoint check. Not used in the integer proof.
    getcontext().prec=40
    d=D(".036");R=D(".1304");h=D(".241")
    for i,j in zip(cuts,cuts[1:]):
        lo,hi,diff=check(i,j,80)
        x=D(i+j)/(2*U);l=D(500050-i)/U
        def val(t,a,b,swap=False):
            if a>=b:return D(0)
            r=d if swap else D(0)
            def prim(z):return ((z-r)/(t-d-z+r)).ln()
            return 2*(prim(b)-prim(a))/(t-d)
        def delta(t,a,b):return val(t,a,b,True)-val(t,a,b)
        L=H=D(0)
        step=(h-l)/1500
        for k in range(1500):
            y=l+(k+D(".5"))*step;t=1-x-y
            cost=2*(t/(t-2*d)).ln()/(t-d)
            a,b=max(l,t/3),min(h,t/2)
            e,f=max(t-h,t/3),min(t-l,t/2)
            s,r=max(a,e),min(b,f)
            dens=max(y-R,(y-d+D(".000006"))/3)
            g=val(t,a,b)+val(t,e,f)-val(t,s,r)
            L+=step*((y-dens)/dens).ln()*max(g-cost,0)/y
            H+=step*(cost+delta(t,a,b)-delta(t,s,r)/2)/y
        assert L>D(lo)/P and H<D(hi)/P and diff>0
        print(i, j, "midpoint gap", round(L-H,10))
if __name__=="__main__":
    if not __debug__:raise RuntimeError("enable assertions")
    extra()
    decimal_check()
