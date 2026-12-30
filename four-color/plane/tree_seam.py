#!/usr/bin/env python3
"""Two-page ports, exact integer counts. Standard library, Python 3.10+.

Test data only. This program is not an input to any Lean file.
"""
from collections import Counter
from functools import cache
from itertools import product

from tree_pair import run, size
from tree_bias import words

# Two triangulations of one 12-gon. Their union has degree five everywhere.
TOP = (1, (1, ((1, ((1, (((1, 1), 1), 1)), (1, 1))), 1)))
BOTTOM = ((((1, ((1, (1, (1, 1))), 1)), 1), (1, 1)), (1, 1))


def chords(t, start=0):
    s = {(start, start + size(t))}
    if t != 1:
        s |= chords(t[0], start)
        s |= chords(t[1], start + size(t[0]))
    return s


def rebase(t):
    a, b = t
    a = (1, a)
    while b != 1:
        a, b = (a, b[0]), b[1]
    return a


def places(t, start=0):
    yield start, t, 1
    if t != 1:
        l, r = t
        for i, s, p in places(l, start):
            yield i, s, (p, r)
        for i, s, p in places(r, start + size(l)):
            yield i, s, (l, p)


def contract(t, i, j, start=0):
    end = start + size(t)
    if j <= start or end <= i:
        yield t, ()
        return
    if i <= start and end <= j:
        yield 1, (t,)
    if t != 1:
        for l, a in contract(t[0], i, j, start):
            for r, b in contract(t[1], i, j, start + size(t[0])):
                if len(a+b) <= 4:
                    yield (l, r), a+b


@cache
def inner(t, forest):
    counts = Counter()
    assert size(t) == sum(map(size, forest))
    for a in range(3):
        for word in words(t, a):
            pos = 0
            u = []
            for s in forest:
                v = run(s, word[pos:pos+size(s)])
                if v is None:
                    break
                u.append(v)
                pos += size(s)
            else:
                counts[tuple(u)+(a,)] += 1
    return counts


@cache
def outer(p, i, r, k):
    counts = Counter()
    assert size(r) == size(p)-1+k
    for b in range(3):
        for w in words(p, b):
            for u in product(range(3), repeat=k):
                if run(r, w[:i]+u+w[i+1:]) == b:
                    counts[u+(w[i],)] += 1
    return counts


def signed(table, k):
    for t in product(range(3), repeat=k):
        d = 0
        s = 1
        for i, c in enumerate(t):
            if c != 2:
                d += s * table[t[:i]+(1-c,)+t[i+1:]]
                s = -s
        assert d == 0


def entry(table, i, j):
    x = [0] * 5
    x[i % 5] = 2
    x[j % 5] = 1
    return table[tuple(x)]


def show(table):
    sides = tuple(entry(table, i, i+1) for i in range(5))
    diagonals = tuple(entry(table, i+1, i-1) for i in range(5))
    for i in range(5):
        assert sides[(i+1) % 5] + diagonals[i] == sides[i] + diagonals[(i+2) % 5]
    assert sum(table.values()) == 6*(sum(sides)+sum(diagonals))
    return sides, diagonals


def check(t, u):
    seen = Counter()
    total = 3 * sum(run(u, w) == 0 for w in words(t))
    for i, a, p in places(t):
        if p == 1 or a == 1:
            continue
        for r, forest in contract(u, i, i+size(a)):
            k = len(forest)
            if k == size(a):
                continue
            f = inner(a, forest)
            g = outer(p, i, r, k)
            signed(f, k+1)
            signed(g, k+1)
            assert sum(c*g[x] for x,c in f.items()) == total
            if k == 4 and not seen[k]:
                print('start', i, 'leaves', size(a), 'slot widths', tuple(map(size, forest)))
                print(' inside | circle and star', show(f))
                print('outside | circle and star', show(g))
            seen[k] += 1
    return total, seen


if __name__ == '__main__':
    edges = chords(TOP) | chords(BOTTOM)
    assert len(edges) == 30 and Counter(v for e in edges for v in e) == {v: 5 for v in range(12)}
    t, u = TOP, BOTTOM
    for _ in range(12):
        t, u = rebase(t), rebase(u)
    assert (t, u) == (TOP, BOTTOM)
    print('common words, tested cuts', check(t, u))
    # Additional instances to exercise one-, two- and three-slot boundaries.
    for lower in ((1, (1, (1, (1, 1)))), ((1, (1, 1)), (1, 1)), (((1, 1), (1, 1)), 1)):
        print('common words, tested cuts', check((((1, 1), (1, 1)), 1), lower))
