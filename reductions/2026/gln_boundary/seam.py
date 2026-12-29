"""Lossless filtered moments on one balanced GF(4) seam, standard library only.

Integers 0,1,2,3 encode 0,1,w,w^2 with w^2=w+1. Addition is XOR.
Colours are NONZERO. A digit in a dot word, unlike a colour, is an exponent.
The dense transform and the mutually recursive inverses use O(n*3^n) field
operations and O(3^n) words. The size of a seam is not bounded in the proofs.
"""
from __future__ import annotations
from functools import reduce
from itertools import product
import argparse
import json
import operator

COLOURS = (1, 2, 3)
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
INV = (0, 1, 3, 2)


def require(cond, reason):
    if not cond:
        raise ValueError(reason)


def power(colour, d):
    require(colour in COLOURS, 'zero does not label a strand')
    return 1 + (colour - 1) * d % 3


def times(*args):
    r = 1
    for a in args:
        r = MUL[r][a]
    return r


def charge(word):
    return reduce(operator.xor, word, 0)


def mark(dots, word):
    return 1 + sum((x - 1) * d for d, x in zip(dots, word, strict=True)) % 3


def size(n):
    require(n >= 0, 'negative arity')
    return (3**n + 3 * (-1)**n) // 4


def digits(n):
    return product(range(3), repeat=n)


def words(n):
    return product(COLOURS, repeat=n)


def keep(d):
    yes = True
    for i in range(len(d) - 1, -1, -1):
        yes = d[i] == 2 * (i % 2) and not yes
    return yes


def layer_counts(n):
    """Counts by total number of dots, without generating the 3**n tests."""
    h = [1]
    ambient = [1]
    for _ in range(n):
        h = [x - y for x, y in zip(ambient, reversed(h), strict=True)] + [0, 0]
        a = [0] * (len(ambient) + 2)
        for i, v in enumerate(ambient):
            a[i] += v
            a[i + 1] += v
            a[i + 2] += v
        ambient = a
    return h


def transform(a, n, inverse=False):
    """Apply the order-three Fourier matrix on each coordinate.

    On input by colours, outputs are moments by exponent. On input by
    exponent, outputs are polynomial values by colour. Inverse swaps
    w and w^2. The normalizing 3^n equals 1 in this field.
    """
    require(len(a) == 3**n, 'dense cube has wrong length')
    v = list(a)
    w, w2 = (MUL[3], MUL[2]) if inverse else (MUL[2], MUL[3])
    width = 1
    for _ in range(n):
        for start in range(0, len(v), 3 * width):
            for i in range(start, start + width):
                j, k = i + width, i + 2 * width
                x, y, z = v[i], v[j], v[k]
                v[i] = x ^ y ^ z
                v[j] = x ^ w[y] ^ w2[z]
                v[k] = x ^ w2[y] ^ w[z]
        width *= 3
    return v


def retained(values, n):
    require(len(values) == 3**n, 'wrong table size')
    require(all(x in range(4) and (not x or not charge(w))
                for x, w in zip(values, words(n))), 'expected a balanced GF(4) table')
    return [v for v, d in zip(transform(values, n), digits(n)) if keep(d)]


def _twist_index(n):
    for y in words(n):
        yield times(*y), charge(y)


def restore(readings, n):
    """Recover a balanced table from retained readings, in lexicographic order.

    Dropping x[0] identifies admissible words with tails of NONZERO charge.
    The missing Fourier coefficients can be recovered by interpolating
    the vanishing condition on the complementary tails of ZERO charge.
    """
    require(len(readings) == size(n), 'one reading per retained word is required')
    require(all(a in range(4) for a in readings), 'reading outside GF(4)')
    if n == 0:
        return list(readings)
    m = n - 1
    src = iter(readings)
    coeff = [0 if keep(d) else next(src) for d in product((2, 1, 0), repeat=m)]
    coeff.reverse()  # now coeff[d] = moment[turn(d)] where d is not retained
    ev = transform(coeff, m)
    missing = interpolate([v if not charge(x) else 0 for v, x in zip(ev, words(m))], m)
    g = transform([u ^ v for u, v in zip(coeff, missing)], m)
    width = 3**m
    result = [0] * (3 * width)
    for j, (tw, s) in enumerate(_twist_index(m)):
        if s:
            result[(s - 1) * width + j] = MUL[tw][g[j]]
        else:
            require(g[j] == 0, 'forbidden tail after extension')
    return result


def interpolate(values, n):
    """Coefficients on retained monomials agreeing with given balanced values.

    Values off the balanced set are ignored. At each level the complementary
    coefficients must vanish, which becomes a restore problem one digit shorter.
    """
    require(len(values) == 3**n, 'wrong interpolation length')
    if n == 0:
        return list(values)
    m, width = n - 1, 3**(n - 1)
    known = [MUL[tw][values[(s - 1)*width+j]] if s else 0
             for j, (tw, s) in enumerate(_twist_index(m))]
    all_moments = transform(known, m)
    z = restore([a for d, a in zip(digits(m), all_moments) if keep(d)], m)
    p = [MUL[INV[tw]][a ^ b] for (tw, _), a, b in zip(_twist_index(m), known, z)]
    return transform(p, m, inverse=True) + [0] * (2 * width)


def first(values, n):
    """Return one cheapest nonzero seam reading; None means identically zero."""
    v = retained(values, n)
    return min(((sum(d), d, a) for d, a in zip((w for w in digits(n) if keep(w)), v, strict=True)
                if a), default=None)


def report(n):
    require(0 <= n <= 600, 'choose 0..600 for the CLI count')
    h = layer_counts(n)
    result = dict(ports=n, possible=3**n, retained=size(n), layers=h,
                  sectors=[sum(h[r::3]) for r in range(3)])
    if n <= 11:
        f = [0 if charge(x) else times(*x) for x in words(n)]
        y = retained(f, n)
        require(restore(y, n) == f, 'round trip failed')
        result['first_twisted_reading'] = first(f, n)
    return result


def main():
    p = argparse.ArgumentParser(description='Balanced GF(4) seam measurements')
    p.add_argument('n', nargs='?', type=int, default=5)
    args = p.parse_args()
    print(json.dumps(report(args.n), indent=2))


if __name__ == '__main__':
    main()
