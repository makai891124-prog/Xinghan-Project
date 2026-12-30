#!/usr/bin/env python3
"""Finite checks of the ordered pair counting argument. Python 3.10+.

Every ordered pair is counted once. Fixed-root word multiplicities are kept
separately. Enumeration is only a check, never an input to the Lean proof.
"""
from argparse import ArgumentParser
from functools import cache
from itertools import product
from math import comb
from tree_pair import trees, size, interior


@cache
def digits(t, open_count=0):
    if t == 1:
        return (open_count,)
    a, b = t
    return digits(a, open_count + 1) + digits(b, 0)


def catalan_trees(n):
    return comb(2*n - 2, n - 1) // n


def windows(n):
    by_code = {digits(t): t for k in range(1, n + 1) for t in trees(k)}
    assert len(by_code) == sum(len(trees(k)) for k in range(1, n + 1))

    def actual(t, start=0):
        yield start, t
        if t != 1:
            yield from actual(t[0], start)
            yield from actual(t[1], start + size(t[0]))

    total = 0
    for t in trees(n):
        d = digits(t)
        assert len(d) == n and sum(d) == n - 1
        sub = set(actual(t))
        for i in range(n):
            matches = [by_code[d[i:j]] for j in range(i+1, n+1) if d[i:j] in by_code]
            assert len(matches) == 1 and (i, matches[0]) in sub
            total += len(matches)
    return total


def check(n):
    group = trees(n)
    assert len(group) == catalan_trees(n)
    rows = [interior(t, 0, 1) for t in group]
    freq = [0] * (2**(n-1) + 1)
    for x, y in product(rows, repeat=2):
        freq[(x & y).bit_count()] += 1
    total = len(group)**2
    distinct = total - freq[0]
    m1 = sum(i * c for i, c in enumerate(freq))
    m2 = sum(i*i * c for i, c in enumerate(freq))
    assert 2**(n-1) * total <= 3**(n-1) * distinct
    assert 32**(n-1) <= 3**(n-1) * n**4 * distinct
    assert m1*m1 <= distinct*m2
    print(f'{n:2} leaves | {windows(n):5} suffixes | {distinct:6}/{total:6} pairs | '
          f'overlap {min(i for i,c in enumerate(freq) if c)}..{len(freq)-1} | '
          f'second moment fraction {m1*m1/(m2*total):.6f}')


def tilt():
    """Two three-leaf pieces with a common root fixed.

    The four possible ordered pairs have weights 4, 2, 2, 4. Repeat these
    pieces in independent slots of one shared parenthesization.
    """
    a, b = (interior(t, 0, 1) for t in trees(3))
    w = [(x & y).bit_count() for x, y in product((a, b), repeat=2)]
    assert w == [4, 2, 2, 4]
    assert 10 * sum(w)**2 == 9 * len(w) * sum(x*x for x in w)
    print('two three-leaf shapes | fixed-root overlaps', w)
    for k in [1, 4, 16, 64]:
        print(f'  repeated {k:2} times | actual fraction 1 | second moment {(9/10)**k:.8f}')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--through', type=int, choices=range(1, 9), default=8)
    args = parser.parse_args()
    for n in range(1, args.through + 1):
        check(n)
    tilt()
