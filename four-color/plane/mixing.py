"""Try all two-record switches on a pentagonal hole in a fixed triangulation.

A 4 at vertex 9 denotes the omitted vertex. Everywhere else, the four
available colours are 0..3. This example is independent of the Lean proofs.
"""
from itertools import permutations

from lanes import digits, proper, NET
from mesh import check, require, validate

X = 9
RECORDS = (
    "01213203042132130",
    "01213230340101232",
    "01213203042131230",
    "01231203042032131",
    "01213203040131232",
)


def inspect(g, f):
    proper(g, f)
    require(f[X] == 4 and f.count(4) == 1)
    row = g[X]
    require(len(row) == 5 and len({f[i] for i in row}) == 4)
    return next(i for i, a in enumerate(row) if f[a] == f[row[(i+2) % 5]])


def rotate(f, order):
    return tuple(order[i] if i != 4 else 4 for i in f)


def splice(g, f, h, t):
    # g is the graph. f and h are the two records.
    q = [i for i in g[X] if f[i] == t]
    ends = {i for i in g[X] if h[i] == t}
    seen = set(q)
    for i in q:
        if i in ends:
            return None
        for j in g[i]:
            if j != X and j not in seen and h[i] == f[j]:
                q.append(j)
                seen.add(j)
    p = tuple(t if i == X else h[i] if i in seen else f[i] for i in range(len(g)))
    validate(g, p)
    return q, p


def blocked(g, f, h):
    n = 0
    for order in permutations(range(4)):
        b = rotate(h, order)
        inspect(g, b)
        for t in range(4):
            require(splice(g, f, b, t) is None)
            n += 1
    return n


def kempe(g, f, start, a, b):
    require(start != X and f[start] in (a, b))
    comp = [start]
    for i in comp:
        for j in g[i]:
            if j != X and f[j] in (a, b) and j not in comp:
                comp.append(j)
    out = [a+b-v if i in comp else v for i, v in enumerate(f)]
    return comp, tuple(out)


def full(g):
    # Independent cross-check. Enumerate proper colourings directly on g,
    # with no palette quotient, path search, or assumptions at the hole.
    out = [-1]*len(g)

    def visit(i):
        if i == len(g):
            validate(g, out)
            yield tuple(out)
            return
        forbidden = {out[j] for j in g[i] if j < i}
        for c in range(4):
            if c not in forbidden:
                out[i] = c
                yield from visit(i+1)

    return list(visit(0))


def direct(good, f, h):
    # A complete p can be obtained with some relative permutation iff
    # every entry differing from f specifies a consistent partial bijection.
    for p in good:
        pairs = {(h[i], v) for i, v in enumerate(p) if i != X and f[i] != v}
        if len({a for a, b in pairs}) == len(pairs) == len({b for a, b in pairs}):
            return True
    return False


def demo():
    g = NET
    check(g)
    require(g[X] == [3, 8, 14, 15, 10])
    A = list(map(digits, RECORDS))
    require([inspect(g, f) for f in A] == list(range(5)))
    n = sum(blocked(g, a, b) for a in A for b in A)
    require(n == 2400)
    good = full(g)
    require(good and not any(direct(good, a, b) for a in A for b in A))
    comp, f = kempe(g, A[1], 4, 2, 3)
    require(set(comp) == {4, 5, 6})
    require(f == digits("01212320340101232"))
    require(inspect(g, f) == 1 and f != A[1])
    require(all(f[i] == A[1][i] for i in g[X]))
    require(blocked(g, f, f) == 96 and not direct(good, f, f))
    h = A[3]
    q, p = splice(g, f, h, 1)
    require(q == [3, 8, 7])
    require(p == digits("01232323010101232"))
    require(p in good and direct(good, f, h))
    print("Blocked ordered attempts from five records", n)
    print("Independent cross-check, complete labelled colourings", len(good))
    print("After exchange", comp, "still self-blocked")
    print("First record    ", "".join(map(str, f)))
    print("Second record   ", "".join(map(str, h)))
    print("Switch at", q)
    print("Valid four      ", "".join(map(str, p)))


if __name__ == "__main__":
    demo()
