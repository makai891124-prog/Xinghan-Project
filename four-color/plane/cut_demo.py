"""Small integer checks for THREE-CUTS, CUT-CUBE and CUT-PARTNERS.

Run python cut_demo.py. No data files, imports outside Python or Lean calls.
This is an experiment, not a premise of any Lean result.
"""
from collections import Counter
from itertools import combinations


def bipyramid(k, two_rings=False):
    """Poles 0,1. One k-cycle or the two rims of an antiprism."""
    def a(i):
        return 2 + i % k

    def b(i):
        return a(i) + (k if two_rings else 0)

    edges = []
    for i in range(k):
        edges.extend(((0, a(i)), (1, b(i)), (a(i), a(i + 1))))
        if two_rings:
            edges.extend(((b(i), b(i + 1)), (a(i), b(i)), (a(i), b(i - 1))))
    return (2 + k * (1 + two_rings), edges)


def graphs():
    yield 'K4', 4, list(combinations(range(4), 2))
    yield 'octahedron', *bipyramid(4)
    yield 'pentagonal bipyramid', *bipyramid(5)
    yield 'icosahedron', *bipyramid(5, True)
    yield 'nonplanar K5 + degree 2', 6, list(combinations(range(5), 2)) + [(0, 5), (1, 5)]


def count_proper(n, edges):
    # Directly choose labels. This procedure never sees the cuts.
    earlier = [[] for _ in range(n)]
    for i, j in edges:
        earlier[max(i, j)].append(min(i, j))

    def extend(prefix):
        u = len(prefix)
        if u == n:
            return 1
        used = {prefix[v] for v in earlier[u]}
        return sum(extend(prefix + [c]) for c in range(4) if c not in used)

    return extend([])


def walsh(values):
    out = list(values)
    stride = 1
    while stride < len(out):
        for start in range(0, len(out), 2 * stride):
            for i in range(start, start + stride):
                a, b = out[i], out[i + stride]
                out[i], out[i + stride] = a + b, a - b
        stride *= 2
    return out


def same_edges(bits, edges):
    return sum(1 << j for j, (u, v) in enumerate(edges)
               if not ((bits >> u) ^ (bits >> v)) & 1)


def check(name, n, edges):
    N = 1 << n
    t = n - 2
    assert len(set(tuple(sorted(e)) for e in edges)) == len(edges) == 3 * t
    B = [same_edges(x, edges) for x in range(N)]
    assert min(b.bit_count() for b in B) == t
    A = {x for x, b in enumerate(B) if b.bit_count() == t}
    coeff = walsh(int(x in A) for x in range(N))
    cube = sum(l ** 3 for l in coeff)
    triples = sum(1 for x in A for y in A if x ^ y in A)
    assert triples * N == cube == count_proper(n, edges) * N
    masks = [(1 << i) ^ (1 << j) for i, j in edges]
    for r, value in enumerate(coeff):
        assert sum(coeff[r ^ p] for p in masks) == -t * value
    for p in masks:
        assert 3 * sum(a * a * coeff[r ^ p] for r, a in enumerate(coeff)) == -cube

    ratios = Counter()
    for x in sorted(A):
        kernel = sum(B[x] & ~by == 0 for by in B)
        all_rows = Counter(B[x] & by for by in B)
        top = Counter(B[x] & B[y] for y in A)
        for e, total in all_rows.items():
            if e.bit_count() == 1:
                assert total == kernel
                ratios[top[e] * 4, total, bool(all_rows[0])] += 1

    print(f'{name}  n={n}  cuts={len(A)}  cube={cube}  proper={triples}')
    print('  spectrum:', sorted(Counter(coeff).items()))
    print('  (4*top, all, x extends) -> pairs:', sorted(ratios.items()))
    return triples, ratios


if __name__ == '__main__':
    for graph in graphs():
        check(*graph)
