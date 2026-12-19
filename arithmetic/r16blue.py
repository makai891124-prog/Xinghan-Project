"""Exact checks for r16blue.md. No analytic inputs are assumed verified here."""
from fractions import Fraction as F
from math import gcd


def log_upper_ratio(x):
    # log x=2 atanh((x-1)/(x+1)), x>=1. Majorize the geometric remainder.
    assert x >= 1
    t = (x-1)/(x+1)
    return 2*sum(t**(2*j+1)/F(2*j+1) for j in range(8)) + (
        2*t**17/(17*(1-t**2)))


def parameters():
    a,b = F('0.5'), F('0.0003')
    times = [F(0)] + [F('.002')*2**i for i in range(7)]
    for i,h in enumerate(times):
        u = min(h,F('.064'))
        cap = a-b-F('1.188')*h
        assert cap > F(1,3)
        assert F('1.094')*u+F(1,3)+F('.08') < a
        assert u+F(1,3)+F('.04')+F('.501') < F('.939')
        gap = 1 - F(2,3)-F('.08')-F('1.188')*u-b
        fee = F('2.001') / gap * F('.45')*(cap-F('.25'))
        assert fee < F('.9')
        print('layers',i,'cross-term cost at most',float(fee))
    assert 1-F('.064')-F(1,3)-2*F('.25008')-188*F('.000128')-F('.0002')>F('.07')
    assert (F('.128')-F('.064')-F('1.08')*F('.04'))/F('.000128')>160
    assert F('1.0001')*F('.9')*F('1.001') < F('.91')
    assert F('.07')*25 > F('.91')
    assert F(40)*F('2e9')*F(5)*F('1e-18') < F('.001')
    c, x, y = F('.4997'), F('.25'), F('.277')
    assert 2/c*log_upper_ratio(y*(c-x)/(x*(c-y))) < F('.87')
    assert 2/(c-F(1,3)) * F('.002') < F('.03')
    t, v, c = F('.308'), F(1,3), F('.4997')
    x = (v-t)/(v+t)
    charge = 2/c*log_upper_ratio(v*(c-t)/(t*(c-v)))
    density = 2*x+2*x**3/3+(c-t)/2*(F('.90')-charge)
    assert density > F('.0806')
    print('singleton density lower bound',float(density))
    for i,lo,hi in ((0,F('.29'),F('.31')), (7,F('.297'),F('.303')),
                     (0,F('.309'),F(1,3))):
        c = a-b-F('1.188')*times[i]
        val = 2 / c * log_upper_ratio(hi*(c-lo)/(lo*(c-hi)))
        assert val < F('.9')
        if hi < F(1,3):
            assert 2*log_upper_ratio(hi/lo)/(c-hi)<F('.9')
        print('interval',lo,hi,'limiting charge below',float(val))


def selberg_small():
    for cutoff in (1,3,8,16,40,100):
        for tiny in (1,2,3,6):
            pf = {}
            for a in range(1,cutoff+1):
                if any(a%(b*b)==0 for b in range(2,a+1)):
                    continue
                if any(a%b==0 for b in range(2,tiny+1)):
                    continue
                pf[a] = sum(gcd(a,b)==1 for b in range(1,a+1))
            h = sum(1/F(x) for x in pf.values())
            def mu(a):
                return (-1)**sum(all(b%d!=0 for d in range(2,b)) and a%b==0
                                  for b in range(2,a+1))
            lam = {a: F(a*mu(a),1)/h*sum(1/F(pf[b]) for b in pf if b%a==0)
                   for a in pf}
            assert lam[1]==1
            assert all(abs(z)<=F(a,pf[a]) for a,z in lam.items())
            assert sum(lam[a]*lam[b]*gcd(a,b)/(a*b)
                       for a in pf for b in pf)==1/h
    print('finite Selberg identities checked')


if __name__ == '__main__':
    parameters()
    selberg_small()


