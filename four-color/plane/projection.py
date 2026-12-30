"""Independently check projection counts and actual Kempe orbits on two examples.

Nothing in the general Lean statements depends on these computations.
"""
from collections import defaultdict
from itertools import combinations

from lanes import NET
from mesh import check, read, require

G22 = read("bcdef,afghic,abijkd,ackle,adlmf,aemgb,bfmnh,bgnopi,bhpqjc,"
           "ciqrk,cjrld,dkrstume,elungf,gmuoh,hnutvp,hovqi,ipvsrj,jqslk,"
           "lrqvt,lsvou,ltonm,otsqp")


def normalize(f):
    # Ignore the hole. A canonical word is an orbit under renaming.
    found = {4: 4}
    return tuple(found.setdefault(v, len(found)-1) for v in f)


def labels(g, x):
    # Restricted growth words enumerate canonically without symmetry weights.
    word = [-1] * len(g)
    word[x] = 4

    def visit(i, last):
        if i == len(g):
            yield tuple(word)
        elif i == x:
            yield from visit(i+1, last)
        else:
            avoid = {word[j] for j in g[i] if j < i}
            for j in range(min(4, last+2)):
                if j not in avoid:
                    word[i] = j
                    yield from visit(i+1, max(last, j))

    return set(visit(0, -1))


def component(g, f, pair, root):
    require(f[root] in pair and 4 not in pair)
    q = [root]
    seen = {root}
    for i in q:
        for j in g[i]:
            if j not in seen and f[j] in pair:
                seen.add(j)
                q.append(j)
    return seen


def switch(f, pair, block):
    return normalize(sum(pair)-v if i in block else v for i, v in enumerate(f))


def orbits(g, family):
    remaining = set(family)
    while remaining:
        first = min(remaining)
        seen = {first}
        queue = [first]
        for f in queue:
            for pair in combinations(range(4), 2):
                used = set()
                for i, v in enumerate(f):
                    if i in used or v not in pair:
                        continue
                    block = component(g, f, pair, i)
                    used |= block
                    t = switch(f, pair, block)
                    require(t in family)
                    if t not in seen:
                        queue.append(t)
                        seen.add(t)
        require(seen <= remaining)
        remaining -= seen
        yield frozenset(seen)


def by_masks(family):
    # Same class by a second method. Split the palette into two pairs.
    contain = defaultdict(set)
    keys = defaultdict(set)
    for f in family:
        for shade in (1, 2, 3):
            key = tuple(i for i, v in enumerate(f) if v in (0, shade))
            # Colour zero is fixed by the first occurring label, so the two
            # sides of the partition cannot be counted in opposite orders.
            contain[key].add(f)
            keys[f].add(key)
    remaining = set(family)
    while remaining:
        todo = [next(iter(remaining))]
        seen = set(todo)
        for f in todo:
            for key in keys[f]:
                new = contain.pop(key, set()) - seen
                seen.update(new)
                todo.extend(new)
        remaining -= seen
        yield frozenset(seen)


def counts(g, x, part):
    n = len(part)
    e = a = b = c = twins = 0
    for f in part:
        rim = g[x]
        good = len({f[j] for j in rim}) == 3
        e += good
        # Only five actual neighbours are tested for a missing colour.
        twins += sum(f[rim[j]] == f[rim[j-2]] for j in range(5))
        m = 0
        for z in range(5):
            p, q, r, s, t = rim[z:] + rim[:z]
            pair = set(range(4)) - {f[t], f[p]}
            if f[q] not in pair or f[s] not in pair or f[r] in pair:
                continue
            m += 1
            require(good == (f[q] == f[s]))
            block = component(g, f, pair, q)
            if s not in block:
                a += 1
                other = switch(f, pair, block)
                require(other in part and good != (len({other[j] for j in rim}) == 3))
            elif good:
                b += 1
            else:
                c += 1
        require(m == 2)
    require(2*n == a + b + c and 4*e == a + 2*b and twins == n + e)
    require((4*e >= n) == (c <= a + 3*b))
    return (n, e, a, b, c, twins)


def one(g, x):
    check(g)
    require(len(g[x]) == 5)
    family = labels(g, x)
    parts = set(orbits(g, family))
    require(parts == set(by_masks(family)))
    return sorted(counts(g, x, s) for s in parts)


if __name__ == "__main__":
    print("N E F S B same-colour diagonals")
    for graph, hole in [(NET, 9), (G22, 15)]:
        print(len(graph), hole, one(graph, hole))
