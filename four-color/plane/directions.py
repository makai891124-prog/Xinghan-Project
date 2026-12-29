"""Twelve directions and a fifth-colour deletion test. Standard library only."""
from itertools import permutations

from lanes import ICO, NET, digits, relabel, proper
from wheels import ORDERS, short_bit, string
from mesh import validate, require


def levels(g, c):
    """A maximum-path relaxation. Also check an actual positive circuit."""
    proper(g, c)
    h = [0] * len(c)
    prev = [None] * len(c)
    for _ in c:
        last = None
        for i, row in enumerate(g):
            for j in row:
                t = h[i] + (1 if c[i] < c[j] else -3)
                if h[j] < t:
                    h[j] = t
                    prev[j] = i
                    last = j
        if last is None:
            require(all(1 <= h[j]-h[i] <= 3
                        for i, row in enumerate(g) for j in row if c[i] < c[j]))
            validate(g, [t % 4 for t in h])
            return h, []
    start = last
    for _ in c:
        start = prev[start]
    path = [start]
    i = prev[start]
    while i != start:
        path.append(i)
        i = prev[i]
    path.reverse()
    arcs = list(zip(path, path[1:]+path[:1]))
    require(all(j in g[i] for i, j in arcs))
    require(sum(1 if c[i] < c[j] else -3 for i, j in arcs) > 0)
    return None, path


def passage(g, c, start):
    """Stop at zero. Visit the positive labels in cyclic order."""
    require(c[start] == 0)
    q = [i for i in g[start] if c[i] == 1]
    parent = {i: None for i in q}
    for i in q:
        for j in g[i]:
            if j not in parent and c[j] == 1 + c[i] % 4:
                parent[j] = i
                q.append(j)
    goal = next((j for j in g[start] if c[j] == 4 and j in parent), None)
    if goal is not None:
        out = []
        while goal is not None:
            out.append(goal)
            goal = parent[goal]
        out.reverse()
        require(len(out) % 4 == 0)
        return [start] + out + [start], None
    z = list(c)
    for i, a in enumerate(c):
        if a and i not in parent:
            z[i] = 1 + (a-2) % 4
    z[start] = 4
    proper(g, z)
    require({i for i, a in enumerate(z) if not a} ==
            {i for i, a in enumerate(c) if not a} - {start})
    return None, z


def main():
    c = digits("012123404302")
    require(all(short_bit(ICO, relabel(c, p)) is None for p in ORDERS))
    h, _ = levels(ICO, c)
    require(h is not None)
    print("hard for short bits", string(c), "heights", h,
          "four", string(v % 4 for v in h))
    # The sole zero is vertex 0. Compare independent criteria.
    inits = [("034312121243", ICO)]
    for raw, g in inits:
        c = digits(raw)
        proper(g, c)
        require(c.count(0) == 1)
        found = set()
        for s in permutations((1, 2, 3, 4)):
            x = relabel(c, (0,) + s)
            a, b = passage(g, x, 0)
            h, _ = levels(g, x)
            require((h is None) == (a is not None))
            if a is not None:
                found.add(len(a)-1)
            require(a is not None)
        require(found == {5, 9})
        print(raw, "lengths including two zero steps", sorted(found))
    # On the larger triangulation, test every zero of a multizero input.
    c = digits("01234304120142313")
    outcomes = []
    for p in ORDERS:
        z = relabel(c, p)
        for i, a in enumerate(z):
            if a == 0:
                a, b = passage(NET, z, i)
                outcomes.append(b is not None)
    require((len(outcomes), sum(outcomes)) == (36, 16))
    print('multizero', len(outcomes), 'removals', sum(outcomes))


if __name__ == "__main__":
    main()
