"""Integer/Rational checks for the score and support bounds in r21blue.md."""

from fractions import Fraction as F
from math import factorial


def ceil(x, y):
    return -((-x) // y)


def log_interval(v):
    r = (v - 1)/(v + 1)
    assert 0 <= r <= F(1, 2)
    lo = sum(2*r**i/i for i in range(1, 52, 2))
    return lo, lo + 2*r**53/(53*(1-r**2))


def euler_check():
    n, P = 2**17, 10**15
    h = F(sum(P//j for j in range(1, n+1)), P)
    a, b = log_interval(F(2))
    assert h-17*b-F(1,n) > F('.5772')
    assert h+F(n,P)-17*a < F('.57722')
    def t(x):
        return sum(x**k/factorial(k) for k in range(15))
    assert t(F('.5772')) > F('1.78103')
    assert t(F('.57722'))+F(2,factorial(15)) < F('1.78109')


def sieve_check():
    # Right and left Darboux sums for the two monotone sieve functions.
    N, P = 2**14, 10**14
    f, Fp, l, u = [[0]*(6*N+1) for _ in range(4)]
    for i in range(N, 6*N+1):
        if i <= 3*N:
            Fp[i] = (356206*N*P)//(100000*i)
            u[i] = ceil(356218*N*P,100000*i)
        else:
            Fp[i] = ((i-1)*Fp[i-1]+f[i-1-N])//i
            u[i] = ceil((i-1)*u[i-1]+l[i-N],i)
        if i > 2*N:
            f[i] = ((i-1)*f[i-1]+Fp[i-N])//i
            l[i] = ceil((i-1)*l[i-1]+u[i-1-N],i)
        assert f[i] <= l[i] and Fp[i] <= u[i]
    print('sieve bounds /',P, 'f5 >=', f[5*N], 'f6 >=', f[6*N], 'F6 <=', u[6*N])
    assert 1000*f[5*N] > 998*P
    assert 10000*f[6*N] > 9995*P
    assert 10000*u[6*N] < 10005*P


def margins():
    a, b, T, c = F('.018'), F(1,3), F('.0525'), F('.409')
    assert c+5*a == F('.499') and b+6*a < F('.499')
    assert F('3.56218')*a/F('.499') < F('.129')
    assert F('.998')/F('1.0005') > F('.997')
    lo, hi = log_interval(T/a)
    assert F('6.419') < lo+(b-T)/T <= hi+(b-T)/T < F('6.420')
    assert c-a-b > T*hi and c-b>T
    assert 1+F('.997')*F('6.419')>F('7.395')
    assert F('1.0005')*F('6.420') < F('6.424')
    assert F('7.395')*F('.870')-F('6.424') > F('.009')
    K = 2**55
    assert 55*a<1<56*a and K*F('1e-21') < F('.00009')
    assert F('6.424')*F('.0001')+56*K*(F('1e-24')+F('1e-21')) < F('.008')

    # Integer sieve caps at a=.175 and h=.0005.
    def cap(t, v):
        return F('2.000002')/(1-t-2*v-F('.00005'))
    A, h, D = F('.175'), F('.0005'), F('.5')
    assert cap(D,A)<F('13.4')<F('3.67')**2
    assert cap(D+b,h)<F('12.1')
    assert F('.807')**2>F('.65')
    assert 5*F('12.1') < F('7.78')**2
    assert F('3.67')**2+(F('3.67')*F('.807')+F('7.78'))**2 < 130
    assert F('.0019')-130*F('.00001') >= F('.0006')
    assert cap(b,A)<F('2.53')**2
    assert 4*cap(2*b,h)<F('4.92')**2
    assert F('2.53')**2+(F('2.53')*F('.807')+F('4.92'))**2<55
    assert 2*cap(D,h)<F('2.84')**2
    assert 3*cap(D+b,h)<F('6.03')**2
    p = F('.571')
    assert p**2 >= F('.325')
    assert (p*F('3.67'))**2+(p*(F('3.67')*F('.807')+F('6.03'))+F('2.84'))**2<69
    assert F('.0019')-69*F('.000025') >= F('.000175')
    print('all scalar margins passed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    euler_check()
    sieve_check()
    margins()
