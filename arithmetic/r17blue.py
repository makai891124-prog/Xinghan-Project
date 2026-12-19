"""Exact numerical checks of r17blue.md. No floating-point decision.
These inequalities do not prove the uniform sieve estimates.
"""
from fractions import Fraction as F
from math import factorial


def log_upper(x):
    t = (x-1)/(x+1)
    assert 0 <= t < 1
    return 2*sum(t**(2*j+1)/(2*j+1) for j in range(40)) + (
        2*t**81/(81*(1-t**2)))


def integral(n=512):
    # t_i=i/(12*n) on 3*n <= i < 4*n.  Take both 1/t factors
    # at the lower endpoints and (1-t-s)^-2 at the upper endpoints.
    d, scale = 12*n, 10**18
    total = sum((scale*d*d)//(i*j*(d-i-j-2)**2)+1
                for i in range(3*n,4*n) for j in range(3*n,4*n))
    return F(total,scale)


def check():
    err = F('1e-10')
    # scalar margin in (5), with w=1/2-t>=1/6.
    # 1/a <= 2/w + 2*1e-6/(w*(w-1e-6)).
    # m-d'm^2 <= 1-d'+err (derivative between zero and one).
    # d' >= (1-t)/2 - 1e-6.
    w = F(1,6)
    dA = 2*F('.000001')/(w*(w-F('.000001'))) + (
        F('1e-6')*2/(w-F('.000001')))
    dm = F('1e-6')+err
    # 1-(1-t)/2 <= 2/3, m*d' <= 1.
    assert dA*(F(2,3)+dm) + 12*dm + 2*4*F('1e-6') + F('1e-12') < F('.0003')
    cross = log_upper(F(6)) + F('.0003')*log_upper(F(4,3))
    assert cross < F('1.793')
    print("cross trace <",float(cross))
    # max (2.000002/(1-t-s-1e-6) - 1/(1-t-s))*(1-t-s)
    assert (F('2.000002')/(1-3*F('1e-6'))-1)**2 < F('1.0001')
    hs = F('1.0001')*integral()
    assert hs < F('.692')**2
    print("off-diagonal squared norm <",float(hs))
    assert F('.288')/145 < F('.002')
    assert F('1.733')**2 > 3
    assert 3 - F('1.733')*F('.692') - F('.002') - F('.0001') > F('1.798')
    assert F('1.798')-F('1.793')>3*F('.001')
    assert F(3)**16*3*F(4**73,factorial(73))<F('1e-45')
    assert F('.25')+F('1e-100')+F('.13710')+150*F('1e-7') < F('.3875')
    # If mu(F^2) = 1 and (1) holds, ||u||^2 <= 1000.
    assert (1+2*32)**2/(1-err)+1000<10**4
    assert F('1e-36') + F('1e-12') + F('1e12')*F('1e-18') < F('1e-4')
    delta = F('.00016')
    ycost = F('1e-6')
    wlo = F(1,6)-delta
    excess = F('1.5')*delta/wlo/F(1,6)
    assert cross + F('.288')*excess < F('1.795')
    # New 1.000002 denominator, m within 1e-8 of 1.
    e = F('2e-6')
    assert 2*e/wlo + (1+e)*2/wlo*(e+F('1e-8')) + 8*ycost+ycost**2 < F('.0003')
    s = F('.000128')
    z = s/1000
    assert s+188*z<F('.000159')
    assert F('.25')-F('.65')*s==F('.2499168')
    h = [(F('.044985'),F('.044990')), (F('.067985'),F('.067990')),
         (F('.137035'),F('.137038'))]
    assert sum(a for a,b in h)==F('.250005')
    assert sum(b for a,b in h)==F('.250018')
    g = 1
    for lo,hi in h:
        g *= (hi-lo)/hi
    assert g>F('1e-13')
    assert F('.000018')<s/5
    assert F('1e-40')+F('1e-12')+F('1e14')*F('1e-20')<F('1e-4')
    print("smooth-layer trace <",float(cross+F('.288')*excess))
    for lo,hi,k in [(F('.25'),F('.284'),1),
                      (F('.302'),F(1,3),1),
                      (F('.25'),F('.311'),2)]:
        n=128
        dx = (hi-lo)/n
        points = [lo+dx*i for i in range(n)]
        scale = 10**14
        upper = F(sum(int(scale*dx*dx/(x*y*(1-x-y-2*dx)**2))+1
                      for x in points for y in points),scale)
        root = F(next(j for j in range(1,1000) if j*j > upper*F('1.0001')*10**6),1000)
        tr = 2*log_upper(hi/lo)+3*log_upper((F('.5')-lo)/(F('.5')-hi))
        tr += F('.009')*log_upper(hi/lo)
        margin = k-(1 if k==1 else F('1.415'))*root-F('.0021')-tr
        print(lo,hi,k,float(margin),float(root),float(tr))
        assert margin > F('.001')*k
    assert 2*(F(1,3)-F('.302'))/(F(1,3)+F('.302')) > F('.098')
    print("scalar checks passed")


if __name__ == "__main__":
    check()
