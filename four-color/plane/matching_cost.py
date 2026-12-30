"""Exact examples of the equality threshold. Run with Python 3.10+.

Uses the generalized Petersen graphs G(5, 1) and G(5, 2).
This demonstration is independent of the Lean proofs.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations


def edge(x, y):
    return min(x, y), max(x, y)


V = frozenset(range(10))
BELT = frozenset(range(5))


def network(step):
    return frozenset(
        e for i in BELT
        for e in (edge(i, (i+1) % 5), edge(i, i+5), edge(i+5, (i+step) % 5+5))
    )


def matchings(edges, vertices=V):
    if not vertices:
        yield frozenset()
        return
    i = min(vertices)
    for j in sorted(vertices):
        if edge(i, j) in edges:
            for rest in matchings(edges, vertices - {i, j}):
                yield rest | {edge(i, j)}


def exits(edges, group):
    return frozenset(e for e in edges if len(group.intersection(e)) == 1)


def check(label, step):
    E = network(step)
    assert len(E) == 15 and all(len(exits(E, {x})) == 3 for x in V)
    P = tuple(matchings(E))
    assert len(set(P)) == len(P)
    belt = exits(E, BELT)
    counts = Counter(len(belt & p) for p in P)
    print(label, 'matchings', len(P), 'belt counts', dict(sorted(counts.items())))
    cuts = {exits(E, set(s)) for r in (1, 3, 5) for s in combinations(V, r)}
    assert all(len(c) >= 3 for c in cuts)
    assert all(len(p & c) % 2 for p in P for c in cuts)
    assert all(len(p & c) == 1 for p in P for c in cuts if len(c) == 3)
    if step == 1:
        assert counts == {1: 5, 3: 5, 5: 1}
        # Find the middle value without specifying a coloring.
        witness = next(p for p in P if len(belt & p) == 3)
        print('A middle matching', sorted(witness))
        return
    assert counts == {1: 5, 5: 1}
    assert all(sum(Fraction(e in p, 6) for p in P) == Fraction(1, 3) for e in E)
    family = tuple(sorted((c for c in cuts if c in P), key=sorted))
    assert len(family) == 6
    price = sum((Fraction(len(c), 3) - 1) / (len(c)-1) for c in family)
    assert price == 1
    print('All six five-edge cuts that are matchings, total price', price)
    for p in P:
        row = [len(c & p) for c in family]
        assert sorted(row) == [1]*5+[5]
        print(*row)
    print('Every matching saturates exactly one of the six cuts.')


if __name__ == '__main__':
    check('Pentagonal prism', 1)
    check('Petersen graph', 2)
