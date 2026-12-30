#!/usr/bin/env python3
"""Small independent tests of the multiplicity estimates. Python 3.10+.

This program neither produces certificates nor supplies data to Lean.
Integers and fractions are exact until display.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import prod

from tree_pair import run, trees, interior, size
from tree_density import digits


def code(a, b):
    return tuple(zip(digits(a), digits(b), strict=True))


def info(p, width):
    """phase, previous (width - 1) entries, current entry, plus final state"""
    rows = Counter((i % width, p[max(0, i-width+1):i], x)
                   for i, x in enumerate(p))
    return (len(p), p[max(0, len(p)-width+1):], frozenset(rows.items()))


def words(t, root=0):
    if t == 1:
        yield (root,)
        return
    for sign in (1, -1):
        for x in words(t[0], (root + sign) % 3):
            for y in words(t[1], (root - sign) % 3):
                yield x + y


def compare(t, direct):
    b = size(t)
    u, x, y = (t, (t, (t, t))), ((t, t), (t, t)), ((t, (t, t)), t)
    high, low = code(u, x), code(u, y)
    assert high != low
    assert high[:b] + high[2*b:3*b] + high[b:2*b] + high[3*b:] == low
    for a in [(), ((9, 1),), ((3, 3),) * (b+1)]:
        for c in [(), ((0, 0), (0, 1)), ((1, 2),) * (2*b)]:
            assert info(a + high + c, b) == info(a + low + c, b)
    if direct:
        counts = [sum(run(s, z) == 0 for z in words(u)) for s in (x, y)]
        assert counts == [4 * 2**(4*b-4), 2 * 2**(4*b-4)]
        print(f'width {b}: same local data | direct counts {counts}')
    base = 16**(4*b)
    assert (25*base - 20)**2 < 25**2 * (base**2 - 4)


def tilted(n):
    high = ((2, 2), (0, 0), (0, 0))
    low = ((2, 1), (0, 1), (0, 0))
    k = n//3
    shapes = trees(n)
    table = {a: interior(a, 0, 1) for a in shapes}
    total = second = corrected = cost = support = projected = 0
    groups = defaultdict(lambda: [0, 0])
    for a, b in product(shapes, repeat=2):
        w = (table[a] & table[b]).bit_count()
        p = code(a, b)
        factors = [{high: (3, 6), low: (6, 3)}.get(p[i:i+3], (4, 5))
                   for i in range(0, n, 3)]
        u = prod(z[0] for z in factors) * w
        v = prod(z[1] for z in factors) * w
        projected += v
        total += w
        second += w*w
        corrected += u
        cost += u*u
        support += (w > 0)
        g = groups[info(p, 1)]
        g[0] += w
        g[1] += w*w
    assert 4**k * total == corrected and 5**k * total == projected
    assert 16**k * second >= cost
    assert 4 * 25**k * total**2 <= 102380**k * second
    raw = Fraction(total**2, second)
    adj = Fraction(corrected**2, cost)
    # Exact optimum for an arbitrary weight on the width-one profile.
    # Cauchy on the profile classes gives sum s_g^2/q_g.
    best = sum(Fraction(s*s, q) for s, q in groups.values() if q)
    assert raw <= best <= support and raw <= adj <= support
    print(f'n={n}: support {support} | ordinary {float(raw):.6f} | '
          f'three-column correction {float(adj):.6f} | '
          f'optimal width-one correction {float(best):.6f}')


if __name__ == '__main__':
    for n in (3, 6):
        tilted(n)
    for b in range(1, 9):
        for i, t in enumerate(trees(b)):
            compare(t, b <= 4 and i == 0)
    print('verified window identities on all base trees of sizes 1 through 8')
