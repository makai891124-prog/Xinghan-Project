"""A transition can leave every old bottleneck and still get stuck.

Python 3.10+, standard library. No list of test configurations or coloring
is an input to any Lean proof. The finite checks below concern three graphs.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from matching_cost import edge, exits, matchings


def generalized_petersen(n, step):
    vertices = frozenset(range(2*n))
    edges = frozenset(
        e for i in range(n)
        for e in (edge(i, (i+1) % n), edge(i, i+n), edge(i+n, (i+step) % n+n))
    )
    assert len(edges) == 3*n
    assert all(len(exits(edges, {i})) == 3 for i in vertices)
    return vertices, edges


def bottlenecks(vertices, edges, m):
    """Saturated cuts are unions of cycles of E minus m, up to complement."""
    parts = []
    unseen = set(vertices)
    while unseen:
        u = unseen.pop()
        part = {u}
        todo = [u]
        while todo:
            v = todo.pop()
            for e in edges-m:
                if v in e:
                    for w in e:
                        if w in unseen:
                            unseen.remove(w)
                            todo.append(w)
                            part.add(w)
        parts.append(part)
    cuts = set()
    for i in range(1, len(parts)):
        for group in combinations(parts[1:], i):
            side = set().union(*group)
            if len(side) % 2:
                cuts.add(exits(edges, side))
    assert all(t <= m for t in cuts)
    if not cuts:
        return set()
    d = min(map(len, cuts))
    return {t for t in cuts if len(t) == d}


def check(label, n, step):
    vertices, edges = generalized_petersen(n, step)
    P = tuple(matchings(edges, vertices))
    assert len(set(P)) == len(P)
    # Check the three-edge restriction directly. An odd cut of size 3
    # violates it exactly when saturated. No odd cut has size 1 here.
    table = {m: bottlenecks(vertices, edges, m) for m in P}
    for m, cuts in table.items():
        assert all(len(c) >= 5 for c in cuts)
        assert (not cuts) == any(m.isdisjoint(v) for v in P)

    ok = {m for m in P if not table[m]}
    bad = set(P) - ok
    print(label, 'total', len(P), 'extendible', len(ok), 'blocked', len(bad))
    for m in sorted(bad, key=sorted):
        old = table[m]
        d = len(next(iter(old)))
        nxt = {v for v in P if all(len(v & c) == 1 for c in old)}
        assert set().union(*nxt) == edges
        assert all(len(c & t) <= 1 for c in old for v in nxt for t in table[v])
        assert all(any(t.isdisjoint(v) for v in nxt) for t in map(set, combinations(m, d-1)))
        # Here the uniform distribution on successors happens to give
        # exactly the residual marginals. This is not assumed in general.
        if label != 'Pentagonal prism':
            for x in edges:
                a = Fraction(sum(x in v for v in nxt), len(nxt))
                assert a == (Fraction(1, d) if x in m else Fraction(d-1, 2*d))
        if label != 'Dodecahedron':
            continue
        assert (len(P), len(ok), len(bad), d, len(old)) == (36, 30, 6, 5, 2)
        assert (len(nxt), len(nxt & ok), nxt & bad) == (25, 20, bad-{m})
        assert Counter(x for v in bad for x in v) == Counter({x: 2 for x in edges})
        for x in edges:
            def rate(rows):
                return Fraction(sum(x in v for v in rows), len(rows))
            assert rate(nxt & bad) == rate(nxt) == rate(nxt & ok)
        # Both bottlenecks partition m. Their two selected ports
        # characterize all 25 successors without knowing the coloring.
        left, right = sorted(old, key=sorted)
        assert left.isdisjoint(right) and left | right == m
        choices = {tuple(sorted(m & v)): v for v in nxt}
        assert len(choices) == 25
        # The five blocked choices form a permutation, so any four
        # forbidden old edges leave a blocked choice compatible.
        assert Counter(x for v in nxt & bad for x in m & v) == Counter(m)
        for group in combinations(m, 4):
            assert any(v.isdisjoint(group) for v in nxt & bad)
        # Each candidate smaller net in MixRaise misses a blocker.
        for group in combinations(m, 4):
            assert any(c.isdisjoint(group) for v in nxt & bad for c in table[v])
        if m == min(bad, key=sorted):
            print('Rows', sorted(left))
            print('Columns', sorted(right))
            print('Rows and columns are the only selected ports on the two old cuts.')
            for x in sorted(left):
                print(' '.join('X' if choices[tuple(sorted((x, y)))] in bad else '.'
                               for y in sorted(right)))
            print('X = blocked again, . = extends')


if __name__ == '__main__':
    check('Pentagonal prism', 5, 1)
    check('Petersen graph', 5, 2)
    check('Dodecahedron', 10, 2)
