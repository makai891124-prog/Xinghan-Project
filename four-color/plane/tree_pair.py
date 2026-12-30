#!/usr/bin/env python3
"""Ordered binary trees and a shared interior. Pure Python 3.10+.

The experiment checks small examples. No output of this script enters Lean.
A leaf is 1, an internal node is a pair. Slots are implicit, from left to right.
"""
from functools import cache
from itertools import product
from collections import Counter
from argparse import ArgumentParser


def run(tree, word):
    """Return the root or None. Zero is a valid axis."""
    it = iter(word)

    def gate(node):
        if node == 1:
            return next(it)
        a, b = map(gate, node)
        if a is None or b is None or a == b:
            return None
        return (-a - b) % 3

    result = gate(tree)
    assert next(it, None) is None
    return result


def wires():
    top = (((1, ((1, 1), 1)), 1), 1)
    bottom = (1, (1, ((1, 1), (1, 1))))
    word = (2, 2, 0, 2, 0, 1)
    assert run(top, word) == run(bottom, word) == 0
    for order in [(0, 1, 2, 3, 4, 5), (1, 0, 2, 4, 3, 5)]:
        count = 0
        for row in product(range(3), repeat=6):
            if run(top, row) is None:
                continue
            if run(bottom, [row[i] for i in order]) is not None:
                count += 1
        print("order", order, "common words", count)
        assert (count > 0) == (order[0] == 0)


@cache
def trees(n):
    if n == 1:
        return (1,)
    return tuple((a, b) for k in range(1, n)
                 for a in trees(k) for b in trees(n - k))


@cache
def size(t):
    return 1 if t == 1 else size(t[0]) + size(t[1])


@cache
def left_fan(t):
    return t == 1 or t[1] == 1 and left_fan(t[0])


@cache
def mirror(t):
    return t if t == 1 else (mirror(t[1]), mirror(t[0]))


def two_fans(t):
    return t == 1 or left_fan(t[0]) and left_fan(mirror(t[1]))


def leading(t, k):
    """Try to undo beginWith on a block of k leaves."""
    if size(t) < k + 1:
        return None
    a, b = t
    if size(t) == k + 1:
        return (a, 1) if b == 1 else None
    sub = leading(a, k)
    return (sub[0], (sub[1], b)) if sub else None


@cache
def derives(t, u):
    if size(t) != size(u):
        return False
    if two_fans(t) or two_fans(u):
        return True
    for a, b in [(t, u), (u, t)]:
        l, r = a
        c, d = b
        if size(l) == size(c) and derives(l, c) and derives(r, d):
            return True
        if (r != 1 and c != 1 and derives(l, c[0])
                and derives(r[0], c[1]) and derives(r[1], d)):
            return True
        for (x, y), w in [(a, b), (mirror(a), mirror(b))]:
            if y == 1:
                continue
            sub = leading(w, size(x))
            if sub and derives(x, sub[0]) and derives(y, sub[1]):
                return True
    return False


@cache
def interior(t, x, y):
    """Small bitsets. Each bit is indexed by the whole base-four word."""
    if x == y:
        return 0
    if t == 1:
        return 1
    a, b = t
    result = 0
    step = 4 ** (size(a) - 1)
    for z in range(4):
        if z == x or z == y:
            continue
        left = interior(a, x, z)
        right = interior(b, z, y)
        while right:
            lo = right & -right
            result |= left << (step * (z + 4 * (lo.bit_length() - 1)))
            right -= lo
    return result


# Anchor p=0, q=1. First three have x=p or y=q.
# Last four ordered by (x=q,y=p) as TT, TF, FT, FF.
TYPES = [(0, 1), (0, 2), (2, 1), (1, 0), (1, 2), (2, 0), (2, 3)]


def survey(n):
    group = trees(n)
    direct = 0
    hist = Counter()
    first = None
    for i, t in enumerate(group):
        upper = [interior(t, x, y) for x, y in TYPES]
        for u in group[i:]:
            lower = interior(u, 0, 1)
            counts = [(a & lower).bit_count() for a in upper]
            assert all(counts[:3]) and counts[3:].count(0) <= 1
            j, g, h, f = counts[3:]
            assert j + f == g + h
            hist[''.join(str(int(k > 0)) for k in counts[3:])] += 1
            if derives(t, u):
                direct += 1
            elif first is None:
                first = (t, u, counts)
    print(n, "leaves,", len(group), "trees,", sum(hist.values()), "pairs,",
          direct, "by rules,", sum(hist.values()) - direct, "outside")
    print("  supports", dict(sorted(hist.items())))
    if first is not None:
        print("  first outside", *first)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=7, choices=range(2, 9))
    args = parser.parse_args()
    wires()
    for order in range(2, args.through + 1):
        survey(order)
