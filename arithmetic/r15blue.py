"""Exact arithmetic checks for the numerical margins of r15blue.md.
They do not check the number-theoretic inputs or the infinite argument.
"""
from math import factorial
from fractions import Fraction as Q


def upper_exp(x, k):
    x = Q(x)
    assert x >= 0 and x < k + 1
    partial = sum(x**j / factorial(j) for j in range(k))
    return partial + (x**k / factorial(k)) / (1 - x / (k + 1))


def lower_exp(x, k):
    x = Q(x)
    assert x >= 0
    return sum(x**j / factorial(j) for j in range(k))


def check():
    ehi = upper_exp(1, 16)
    elo = lower_exp(1, 16)
    assert ehi < Q('2.72') and ehi + 1 / elo - 2 < Q('1.09')
    assert Q('1.72') + Q('1.09') / Q('.08') < 16
    e0 = Q(4**45, factorial(45))
    # Successive factorial ratios never exceed 16/(46*47).
    loss = ehi**16 * (2 + e0) * e0 / (1 - Q(16, 46*47))
    assert loss < Q('1e-20')
    assert Q('.881') + Q('.094') + 94 * Q('.000128') < 1
    print("Grouped sieve relative error at most", float(loss))
    h = [(Q('.044975'), Q('.04499')), (Q('.067975'), Q('.06799')),
         (Q('.13708'), Q('.13710'))]
    g = Q(1)
    for lo, hi in h:
        g *= (hi - lo) / hi  # log(hi/lo) >= (hi-lo)/hi
    assert g > Q('1e-11')
    assert sum(t[0] for t in h) == Q('.25003')
    assert sum(t[1] for t in h) == Q('.25008')
    assert Q('3e9')**2 * g * Q('.8e-7') > 1
    eta = Q('1e-9')
    assert Q('.25') + eta + Q('.13710') + Q('.000001') + Q('.00004') < Q('.3875')
    s = [Q(0)] + [Q('.002')*2**i for i in range(7)]
    b = [Q('.25') + eta] + [Q('.25') - Q('.65') * d for d in s[1:]]
    for i in range(1, 8):
        z = s[i] / 1000
        assert s[i] + 2 * b[i] + 94 * z < Q('.5')
        assert s[i]/2 + b[i] + Q('.250081') + 94*z < Q('.5')
        assert (s[i]/2 - Q('1.08e-6'))/z > 490
        for j in range(i):
            for low, high, upper, margin in [
                (b[i], Q('.25') - Q('.53')*s[i], s[i], 148),
                (Q('.25') - Q('.53')*s[i], Q('.25') - Q('.25')*s[i], Q('.8')*s[i], 78),
                (Q('.25') - Q('.25')*s[i], b[0], s[i]/2, 80)
            ]:
                assert upper + high + b[i] + 94*z < Q('.5')
                assert (upper - s[j] - Q('1.08') * (b[j] - low))/z > margin
        print(i, 'z', float(z), 'B', float(b[i]))
    assert 7 * 10**4 / elo**(148-16) < Q('1e-30')
    assert 10**4 / elo**(78-16) < Q('1e-21')
    assert 10**4 / elo**(490-16) < Q('1e-190')


if __name__ == '__main__':
    check()
