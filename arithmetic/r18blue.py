"""Rational checks of the finite budget margins in r18blue.md.
No asymptotic theorem or previous sieve argument is checked by this code."""
from fractions import Fraction as F
from math import isqrt


def sqrt_up(x):
    n = 10**45
    return F(isqrt(int(x*n*n))+1, n)


def main():
    tmax = F(1,3)
    for narrow in (True, False):
        z, delta = (F('1e-60'), F('1e-6')) if narrow else (F('.000128'), F('.152224'))
        s = z*1000
        assert s+188*z+F('1e-7') < delta
        assert s+tmax+94*z < F('.5')
        assert s+tmax+F('.501')+188*z < 1
        assert F('.5')-tmax-delta > F('.0144')
        cap = F('8.01') if narrow else 104
        trace = F('1.793') if narrow else 30
        ratio = (1+tmax+delta)/(F('.5')-tmax-delta)
        assert (ratio+F('.0003'))/(1-F('2e-6')) < cap
        cross = F('5.001') if narrow else F('10.1')
        assert F('2.000002')/(1-2*tmax-delta)-1+F('1e-8') < cross
        C = F('6.5') if narrow else 62
        assert cross*sqrt_up(F('.288'))+sqrt_up(cap*trace)<C
        if narrow:
            assert F('3.001')+F(1,145)+cap < F('11.02')
        else:
            assert cross+cap<115
            assert cap*F('.288')<30
            assert F('5.001')*F('.288') < F('1.45')
        cases = [(F('.0001'),3),(F('.01'),4),(F('.05'),9)] if narrow else [(F('.001'),50)]
        for a,k in cases:
            d = 1-F('1e-8')-(F('11.02') if narrow else 115)*a
            D = F('.692') if narrow else F('1.45')
            B = F('1.795') if narrow else 30
            lower = k*(1-F('1e-5'))-D*sqrt_up(k)-B-C*C*a/(d-F('1e-5'))
            assert lower > k*F('.0001')
            print('a', float(a), 'k', k, 'trace lower', float(lower))
    assert 1-F('1e-8')-115*F('.008')>F('.079')
    assert F('1e16')*sqrt_up(F('2e-60'))<F('1e-13')
    assert F('1e-40')+F('4e-10')+F('4e12')*F('1e-20')<F('1e-6')
    assert F('.50008')-F('.1')*F('.002')<F('.5')
    print('all checks passed')


if __name__ == "__main__":
    main()
