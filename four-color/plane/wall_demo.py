"""Exact checks for FORK-TEST and FIVE-WALL. Run python wall_demo.py.

The graph constructors and direct coloring count are shared with cut_demo.
All other steps use only bit differences, connected components and parity.
This is a finite test, independent of the Lean proofs.
"""
from collections import Counter

from cut_demo import bipyramid, count_proper, graphs


def bit(x, i):
    return (x >> i) & 1


def components(n, edges, x):
    # Track exactly the edges whose endpoints have equal first bits.
    nb = [[] for _ in range(n)]
    for a, b in edges:
        if bit(x, a) == bit(x, b):
            nb[a].append(b)
            nb[b].append(a)
    comp = [-1] * n
    parity = [0] * n
    conflict = False
    parts = 0
    for a in range(n):
        if comp[a] != -1:
            continue
        comp[a] = parts
        parts += 1
        todo = [a]
        while todo:
            u = todo.pop()
            for v in nb[u]:
                if comp[v] == -1:
                    parity[v] = 1 - parity[u]
                    comp[v] = comp[u]
                    todo.append(v)
                elif parity[v] == parity[u]:
                    conflict = True
    return comp, parts, not conflict


def wall_bits(n, edges):
    bits = [0] * (1 << n)
    for j, (a, b) in enumerate(edges):
        for x in range(len(bits)):
            bits[x] |= (bit(x, a) ^ bit(x, b)) << j
    return bits


def third_points(n, edges):
    nb = [set() for _ in range(n)]
    for a, b in edges:
        nb[a].add(b)
        nb[b].add(a)
    common = [sorted(nb[a] & nb[b]) for a, b in edges]
    assert all(len(c) == 2 for c in common)
    # Explicitly check the local deletion condition of CutSite.
    for a, b in edges:
        for t in range(n):
            rest = set(range(n)) - {a, b, t}
            todo = [rest.pop()]
            while todo:
                v = todo.pop()
                extend = rest & nb[v]
                todo.extend(extend)
                rest -= extend
            assert not rest
    return common


def test(name, n, edges, has_sites=True):
    assert len(edges) == len(set(tuple(sorted(e)) for e in edges)) == 3 * n - 6
    bits = wall_bits(n, edges)
    full = (1 << len(edges)) - 1
    cuts = [x for x, mask in enumerate(bits) if mask.bit_count() == 2 * n - 4]
    assert max(m.bit_count() for m in bits) == 2 * n - 4
    common = third_points(n, edges) if has_sites else None
    ratios = Counter()
    weights = {}
    maximum = set(cuts)
    for x in cuts:
        gap = full ^ bits[x]
        comp, parts, ok = components(n, edges, x)
        errors = Counter()
        top = Counter()
        for y, wall in enumerate(bits):
            miss = gap & ~wall
            errors[miss] += 1
            if y in maximum:
                top[miss] += 1
        w = 2 ** parts
        assert errors[0] == (w if ok else 0)
        for j in range(len(edges)):
            e = 1 << j
            if not errors[e]:
                continue
            assert errors[e] == w
            if has_sites:
                c, d = common[j]
                assert (4 * top[e] != w) == (comp[c] == comp[d]) == ok
                assert 4 * top[e] in (0, w, 2 * w)
                ratios[4 * top[e] // w, ok] += 1
            weights[x, e] = (w, top[e])

    count = count_proper(n, edges)
    size_five = set(m for m in bits if m.bit_count() == 5)
    rows = Counter()
    for m in size_five:
        hist = Counter()
        for x in cuts:
            chosen = m & ~bits[x]
            if chosen.bit_count() == 1 and (x, chosen) in weights:
                w, top = weights[x, chosen]
                assert top == 0
                hist[w] += 1
        assert count == 3 * sum(w * k for w, k in hist.items())
        rows[tuple(sorted(hist.items()))] += 1
    print(name, 'proper', count, 'ratios', sorted(ratios.items()))
    print('  distinct 5-edge cuts:', len(size_five), 'weight profiles:', sorted(rows.items()))
    return rows


def from_rotation(rows):
    """plantri alphabetical rotation format. Check that all faces are triangles."""
    nb = [[ord(c) - ord('a') for c in row] for row in rows.split(',')]
    n = len(nb)
    darts = {(i, j) for i in range(n) for j in nb[i]}
    assert len(darts) == 6 * n - 12 == sum(map(len, nb))
    assert all(i != j and (j, i) in darts for i, j in darts)
    vertices = {0}
    for _ in range(n):
        vertices |= {v for u in vertices for v in nb[u]}
    assert len(vertices) == n

    def step(pair):
        a, b = pair
        return b, nb[b][(nb[b].index(a) + 1) % len(nb[b])]

    assert all(step(step(step(d))) == d for d in darts)
    # Every oriented edge appears once, so n - |E| + |F| = 2.
    return n, sorted((i, j) for i, j in darts if i < j)


if __name__ == '__main__':
    for label, n, edges in graphs():
        test(label, n, edges, has_sites=not label.startswith('nonplanar'))
    test('triangular bipyramid', *bipyramid(3), has_sites=False)
    n, edges = bipyramid(4)
    test('octahedron + one stacked face', n + 1,
         edges + [(0, n), (2, n), (3, n)], has_sites=False)
    test('hexagonal antiprism + poles', *bipyramid(6, True))
    small = test('nine points', *from_rotation(
        'bcde,aefgc,abghid,acie,adifb,beihg,bfhc,cgfi,chfed'))
    assert small == {((4, 4), (8, 4)): 2, ((4, 8), (8, 2)): 2}
    large = test('fifteen points', *from_rotation(
        'bcdefg,aghic,abijd,acjke,adklf,aelmg,afmhb,bgmni,bhnjc,'
        'cinokd,djole,ekomf,flonhg,hmoji,jnmlk'))
    assert large == {((4, 8), (8, 28)): 6, ((4, 16), (8, 20), (16, 2)): 6}
