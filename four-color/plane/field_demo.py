"""Small independent checks for FIELD-MOMENTS, FIELD-DOOR and FIELD-PARITY.

Run python -B field_demo.py with Python 3.10 or newer. No Lean source reads
these examples. Brute force is confined to the illustrated inputs.
"""
from fractions import Fraction
from itertools import combinations, product
from functools import reduce
from math import prod
from operator import xor

# Use the polynomial basis 1, a with a^2 = a + 1. Integer bits 0,1,2,3
# stand for 0, 1, a, a+1. Positive field elements cycle in this order.
F = range(4)
PAIRS = tuple(combinations(range(5), 2))
PENTAGON = tuple((i, (i+1) % 5) for i in range(5))
PATCH = PENTAGON + ((0, 2), (0, 3))


def times(a, b):
    return 1 + (a+b-2) % 3 if a and b else 0


def multiply(xs):
    return reduce(times, xs, 1)


def add(xs):
    return reduce(xor, xs, 0)


def power(x, n):
    return multiply([x]*n)


def graph_value(E, f):
    return multiply(f[i] ^ f[j] for i, j in E)


def marker_value(m, f):
    return multiply(power(x, n) for n, x in zip(m, f, strict=True))


def door(w):
    return add(times(w[i], w[j]) for i, j in PAIRS)


def solve(n, E):
    """List the proper assignments in a small test graph."""
    previous = [[] for _ in range(n)]
    for i, j in E:
        assert i != j
        previous[max(i, j)].append(min(i, j))

    def go(f):
        if len(f) == n:
            yield f
            return
        forbidden = {f[j] for j in previous[len(f)]}
        for a in F:
            if a not in forbidden:
                yield from go(f+(a,))
    return tuple(go(()))


def kempe_bag(E, solutions):
    """Close the first assignment under arbitrary two-colour refills."""
    bag = {solutions[0]}
    while True:
        size = len(bag)
        for a, b in combinations(F, 2):
            def join(f):
                return tuple(a if x == b else x for x in f)
            patterns = {join(f) for f in bag}
            bag.update(f for f in solutions if join(f) in patterns)
        if len(bag) == size:
            break
    assert all(graph_value(E, f) for f in bag)
    return bag


def exact(E, bag, m, z):
    """The normalized moment over the rationals, keeping edge signs."""
    w = tuple(Fraction(1, prod(z[i]-z[j] for j in F if j != i)) for i in F)
    return sum(prod(w[a]*z[a]**h for a, h in zip(f, m, strict=True)) *
               prod(z[f[i]]-z[f[j]] for i, j in E) for f in bag)


def endpoint_vectors(n, E):
    for choices in product(*E):
        yield tuple(choices.count(i) for i in range(n))


def tips(vectors, m):
    def ok(a, b):
        return a+b > 0 and (a+b) % 3 == 0
    return sum(all(ok(a, b) for a, b in zip(x, m, strict=True)) for x in vectors)


def ten_counts(vectors, m):
    return tuple(tips(vectors, tuple(a+(v in pair) for v, a in enumerate(m)))
                 for pair in PAIRS)


def icosahedron():
    return (PENTAGON + tuple((i, 5) for i in range(5)) +
            tuple(e for i, j in PENTAGON
                  for e in ((6+i, i), (6+i, j), (6+i, 11), (6+i, 6+j))))

def test_rational():
    E = icosahedron()
    A = solve(12, E)
    B = kempe_bag(E, A)
    assert (len(A), len(B)) == (240, 24)
    for z, expected in [((1, 2, 3, 4), (0, -1, -10)), ((-2, 4, 8, 11), (0, -1, -21))]:
        values = tuple(exact(E, B, (1, 2, 0, 0, 0, h)+(0,)*6, z) for h in (2, 3, 4))
        assert values == expected
        print("icosahedron, bag 24/240", z, "degrees 5 6 7", *values)


def test_door():
    for w in product(F, repeat=5):
        total = add(multiply(a ^ x for x in w) for a in F)
        assert total == door(w)
        if graph_value(PENTAGON, w):
            assert bool(total) == (len(set(w)) == 3)

    A = solve(5, PATCH)
    assert len(A) == 96 and sum(bool(door(f)) for f in A) == 24
    vec = tuple(endpoint_vectors(5, PATCH))
    assert len(vec) == 128
    seen = {d: 0 for d in range(16)}
    for m in product(F, repeat=5):
        signal = add(multiply((graph_value(PATCH, f), marker_value(m, f), door(f))) for f in A)
        nums = ten_counts(vec, m)
        assert signal == sum(nums) % 2
        if signal:
            assert sum(m) in (6, 9, 12, 15)
            seen[sum(m)] += 1
        if m in [(0, 0, 1, 2, 3), (1, 2, 3, 0, 0)]:
            print("markers", m, "ten counts", nums, "signal", signal)
    print("degree and number of odd rows", [(d, k) for d, k in seen.items() if k])
    assert seen[6] > 0


if __name__ == "__main__":
    test_rational()
    test_door()
    print("Checked the examples only.")
