"""Read one fixed five-colouring in twelve cyclic orders.

The bit, the lane count and the integer lift are checked independently.
These finite tests do not enter the Lean proofs.
"""
from collections import Counter, deque
from itertools import permutations
import sys

from lanes import (ICO, NET, TRAPS, INITIAL, canonical, digits, relabel, sides,
                   proper, odd_counts, swaps, solutions)
from mesh import check, require, validate

# Maps from old names to residues, up to rotations and reflection.
ORDERS = [(0,) + p for p in permutations((1, 2, 3, 4)) if p[0] < p[-1]]


def short_bit(g, c):
    """Find a bit that flips on every step of size 1 modulo 5."""
    b = [-1] * len(g)
    for i in range(len(g)):
        if b[i] >= 0:
            continue
        b[i] = 0
        queue = [i]
        for x in queue:
            for y in g[x]:
                if (c[y]-c[x]) % 5 not in (1, 4):
                    continue
                if b[x] == b[y]:
                    return None
                if b[y] < 0:
                    b[y] = 1-b[x]
                    queue.append(y)
    return tuple(b)


def short_arc(a, b):
    d = (b-a+5) % 10 - 5
    require(1 <= abs(d) <= 3)
    return d


def lift(g, T, c, b):
    """Keep the same five-colour residue and bit through integration."""
    t = tuple(x if x % 2 == y else x+5 for x, y in zip(c, b))
    require(all(sum(short_arc(t[i], t[j]) for i, j in sides(tri)) == 0 for tri in T))
    h = [None] * len(t)
    h[0] = t[0]
    queue = [0]
    for x in queue:
        for y in g[x]:
            v = h[x] + short_arc(t[x], t[y])
            if h[y] is None:
                h[y] = v
                queue.append(y)
            require(v == h[y])
    require(all(v % 10 == i for v, i in zip(h, t)))
    four = [v % 4 for v in h]
    validate(g, four)
    naive = [(x, y) for x, row in enumerate(g) for y in row
             if x < y and t[x] % 4 == t[y] % 4]
    return t, h, four, naive


def string(xs):
    return "".join(map(str, xs))


def inspect(g, s):
    T = check(g)
    c = digits(s)
    proper(g, c)
    results = Counter()
    for p in ORDERS:
        z = relabel(c, p)
        a, d = odd_counts(T, z)
        b = short_bit(g, z)
        require((d == 0) == (b is not None))
        results[a, d] += 1
        if b is not None:
            t, h, four, bad = lift(g, T, z, b)
            print("names", string(p), "residues", string(z), "bits", string(b),
                  "ticks", string(t), "height", h, "four", string(four),
                  "direct mod 4 conflicts", bad)
    print("input", s, "counts (short, long)", sorted(results.items()))
    return results


def score(T, c):
    return min(odd_counts(T, relabel(c, p))[1] for p in ORDERS)


def min_edges(g, states):
    edges = [(i, j) for i, row in enumerate(g) for j in row if i < j]
    low = [len(edges)+1, len(edges)+1]
    for c in states:
        for p in ORDERS:
            z = relabel(c, p)
            e = sum((z[i]-z[j]) % 5 in (1, 4) for i, j in edges)
            if e < max(low):
                ok = int(short_bit(g, z) is not None)
                low[ok] = min(low[ok], e)
    print("minimum short edges, failing / passing", low)
    require(low == [18, 19])


def full_check():
    """Traverse swaps backwards from the states passing at least one test."""
    T = check(NET)
    h = {c: score(T, c) for c in solutions(NET)}
    min_edges(NET, h)
    levels = {c: 0 for c, r in h.items() if r == 0}
    queue = deque(levels)
    while queue:
        c = queue.popleft()
        for _, v in swaps(NET, c):
            w = canonical(v)
            if w not in levels and h[w] >= h[c]:
                levels[w] = levels[c]+1
                queue.append(w)
    print("17 faces by score", sorted(Counter(h.values()).items()),
          "by distance", sorted(Counter(levels.values()).items()))
    require(len(h) == len(levels) == 34912)
    require(Counter(h.values()) == {0: 6004, 2: 28622, 4: 286})
    require(Counter(levels.values()) == {0: 6004, 1: 18058, 2: 10658, 3: 192})


def fifth_only():
    """Keep vertex 0 at name 4. Move further independent vertices to 4."""
    g = NET
    c = digits("41230320121201303")
    proper(g, c)
    require(c[0] == 4 and len(g[0]) == 5 and c.count(4) == 1)
    available = [i for i in range(1, len(g)) if i not in g[0]]
    total = 0
    for m in range(1 << len(available)):
        extra = {i for j, i in enumerate(available) if (m >> j) & 1}
        if any(w in extra for i in extra for w in g[i]):
            continue
        total += 1
        z = tuple(4 if i in extra else a for i, a in enumerate(c))
        proper(g, z)
        require(all(short_bit(g, relabel(z, p)) is None for p in ORDERS))
    require(total == 68)
    print("independent extra sets without escape", total)


def main():
    fifth_only()
    require(len(ORDERS) == 12)
    require(inspect(ICO, INITIAL) == {(2, 4): 6, (4, 2): 6})
    for s in TRAPS:
        require(inspect(NET, s)[2, 0] == 1)
    if "--all17" in sys.argv:
        full_check()


if __name__ == "__main__":
    main()
