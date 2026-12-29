"""Repeated differences of proper five-colourings, checked from rotations.

All computations are separate from the Lean proof.  The default replay
needs no generator.  --all17 traverses the larger normalized example.
"""
from collections import Counter, deque
from itertools import combinations, permutations
import sys

from mesh import read, check, require, validate
from six import NET
from frame import GRAPH

ICO = read("bcdef,afghc,abhid,acije,adjkf,aekgb,bfklh,bglic,chljd,dilke,ejlgf,gkjih")
INITIAL = "012123034041"
TRAPS = ("01234304120142313", "01234204120142313",
         "01231234042301204", "01231434042301204")
LABELS = tuple((0, 1) + p for p in permutations((2, 3, 4)))


def digits(s):
    return tuple(map(int, s))


def relabel(c, p):
    return tuple(p[x] for x in c)


def canonical(c):
    names = {}
    return tuple(names.setdefault(x, len(names)) for x in c)


def proper(g, c):
    require(len(c) == len(g) and all(0 <= a < 5 for a in c))
    require(all(c[v] != c[w] for v, row in enumerate(g) for w in row))


def sides(t):
    return zip(t, t[1:] + t[:1])


def lanes(T, c):
    # Two eligible ports per triangle. The third label is the arithmetic
    # midpoint exactly when the edge is the minority difference.
    flags = {}
    links = [[] for _ in T]
    for i, (a, b, d) in enumerate(T):
        for x, y, z in ((a, b, d), (b, d, a), (d, a, b)):
            if (c[x] + c[y] - 2*c[z]) % 5:
                if (y, x) in flags:
                    j = flags[y, x]
                    links[i].append(j)
                    links[j].append(i)
                flags[x, y] = i
    used = set()
    for i in sorted(range(len(T)), key=lambda v: len(links[v])):
        if i in used:
            continue
        v = i
        chain = []
        while v is not None:
            used.add(v)
            chain.append(v)
            v = next((w for w in links[v] if w not in used), None)
        yield chain


def voices(T, c):
    return [Counter((c[y]-c[x]) % 5 for x, y in sides(t)).most_common(1)[0][0]
            for t in T]


def odd_counts(T, c):
    a, b = 0, 0
    v = voices(T, c)
    require(v.count(1) == v.count(4) and v.count(2) == v.count(3))
    for chain in lanes(T, c):
        require(all((v[i]+v[j]) % 5 == 0 for i, j in zip(chain, chain[1:])))
        if len(chain) % 2:
            if v[chain[0]] in (1, 4):
                a += 1
            else:
                b += 1
    return a, b


def count(T, c):
    return sum(len(t) % 2 for t in lanes(T, c))


def optimum(T, c):
    return min(count(T, relabel(c, p)) for p in LABELS)


def decode(g, T, c):
    proper(g, c)
    chosen = set()
    for chain in lanes(T, c):
        require(len(chain) % 2 == 0)
        for a, b in zip(chain[::2], chain[1::2]):
            common = tuple(sorted(set(T[a]) & set(T[b])))
            require(len(common) == 2)
            chosen.add(common)
    edge = {}
    for x, row in enumerate(g):
        for y in row:
            e = tuple(sorted((x, y)))
            edge[x, y] = 3 if e in chosen else (1 if (c[x]-c[y]) % 5 in (1, 4) else 2)
    require(all({edge[e] for e in sides(t)} == {1, 2, 3} for t in T))
    colours = {0: 0}
    queue = [0]
    for x in queue:
        for y in g[x]:
            value = colours[x] ^ edge[x, y]
            if y not in colours:
                queue.append(y)
                colours[y] = value
            require(value == colours[y])
    out = [colours[i] for i in range(len(g))]
    validate(g, out)
    return "".join(map(str, out))


def swaps(g, c):
    for a, b in combinations(range(5), 2):
        rest = {v for v, x in enumerate(c) if x in (a, b)}
        while rest:
            q = [min(rest)]
            rest.remove(q[0])
            for v in q:
                for w in g[v]:
                    if w in rest:
                        q.append(w)
                        rest.remove(w)
            changed = list(c)
            for v in q:
                changed[v] = a + b - c[v]
            yield (a, b, tuple(sorted(q))), tuple(changed)


def trace(g, c, events, normalize):
    T = check(g)
    proper(g, c)
    scores = [optimum(T, c)]
    for key in events:
        c = dict(swaps(g, c))[key]
        if normalize:
            c = canonical(c)
        proper(g, c)
        scores.append(optimum(T, c))
    p = next(z for z in LABELS if count(T, relabel(c, z)) == 0)
    print("trajectory", scores, "order", p, "four", decode(g, T, relabel(c, p)))
    return scores


def check_traps(g, T):
    for i, s in enumerate(TRAPS):
        c = digits(s)
        proper(g, c)
        require(optimum(T, c) == 2)
        nbr = {canonical(v) for _, v in swaps(g, c)}
        below = {v for v in nbr if optimum(T, v) <= 2}
        require(below == {c, digits(TRAPS[i ^ 1])})
        print(s, "distinct outcomes by score", sorted(Counter(optimum(T, v) for v in nbr).items()))


def solutions(g):
    """Normalized under renaming colours, in first-occurrence order."""
    c = []
    def grow(hi):
        i = len(c)
        if i == len(g):
            yield tuple(c)
            return
        for x in range(min(hi+2, 5)):
            if all(c[j] != x for j in g[i] if j < i):
                c.append(x)
                yield from grow(max(hi, x))
                c.pop()
    yield from grow(-1)


def full_check():
    T = check(NET)
    score = {c: optimum(T, c) for c in solutions(NET)}
    require(len(score) == 34912)
    seen = {c for c, r in score.items() if not r}
    queue = deque(seen)
    while queue:
        c = queue.popleft()
        for _, v in swaps(NET, c):
            w = canonical(v)
            if w not in seen and score[w] >= score[c]:
                seen.add(w)
                queue.append(w)
    require(set(score).difference(seen) == set(map(digits, TRAPS)))
    print("17 faces", len(score), "non-increasing escape", len(seen))


def main():
    c = digits(INITIAL)
    T = check(ICO)
    require([odd_counts(T, relabel(c, p)) for p in LABELS] == [(2, 4)]*6)
    require(trace(ICO, c, [(0, 2, (0, 2, 4, 9)), (2, 3, (9,)), (2, 4, (0,))], False)
            == [6, 2, 2, 0])
    uses_five = digits("12023013101304")
    require(len(set(uses_five)) == 5)
    print("14 faces, all five used", decode(GRAPH, check(GRAPH), uses_five))
    check_traps(NET, check(NET))
    route = [(0, 1, (0, 1, 6)), (1, 4, (4, 10)), (1, 2, (4,)),
             (3, 4, (3, 5, 10, 12, 16))]
    require(trace(NET, digits(TRAPS[0]), route, True) == [2, 4, 4, 4, 0])
    if "--all17" in sys.argv:
        full_check()


if __name__ == "__main__":
    main()
