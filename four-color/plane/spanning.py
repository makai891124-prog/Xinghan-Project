"""Directly test an edge-sum criterion and a limitation on a small drawing.
All vertices of a chosen set K have colour 3, all others use 0,1,2.
An edge joining x and i is the sole edge in K. The test is independent of Lean.
"""
from functools import cache
from itertools import combinations

from kempe17 import G
from mesh import read, validate, require

SMALL = [[1, 5], [0, 2, 5], [1, 3, 4], [2, 4], [2, 3, 5], [0, 1, 4]]
OTHER = read("bcdef,afghc,abhid,acijke,adkf,aekgb,bfkjh,bgjic,chjd,dihgk,djgfe")


def edges(g):
    return {(i, j) for i, a in enumerate(g) for j in a if i < j}


def subsets(items):
    for n in range(len(items) + 1):
        for x in combinations(items, n):
            yield frozenset(x)


def span_sum(g, k, b):
    # Decompose all edge sets according to the connected component of b.
    # Summing (-1)^|F| outside this component gives zero unless the outside
    # vertices induce no edges. This recurrence is over the integers.
    masks = [sum(1 << j for j in row) for row in g]

    @cache
    def independent(s):
        if not s:
            return True
        i = (s & -s).bit_length() - 1
        return not (s & masks[i]) and independent(s & (s - 1))

    @cache
    def solve(s):
        rest = s ^ (1 << b)
        t = rest
        value = int(independent(s))
        while t:
            if independent(t):
                value -= solve(s ^ t)
            t = (t - 1) & rest
        return value

    require(b not in k)
    return solve(sum(1 << v for v in range(len(g)) if v not in k))


def flood(f, e, a, pair):
    done = {a}
    queue = [a]
    for x in queue:
        for y, z in e:
            if x == z:
                y, z = z, y
            if x == y and z not in done and f[z] in pair:
                done.add(z)
                queue.append(z)
    return done


def thirds(g, k, b):
    # Fix b to zero only. Keep all other colour names.
    rows = [3 if j in k else -1 for j in range(len(g))]
    rows[b] = 0

    def go(i):
        if i == len(g):
            yield tuple(rows)
        elif rows[i] != -1:
            yield from go(i+1)
        else:
            for v in range(3):
                if all(rows[j] != v for j in g[i]):
                    rows[i] = v
                    yield from go(i+1)
                    rows[i] = -1

    yield from go(0)


def inspect(g, k, a, b):
    require(a != b and a not in k and b not in k)
    e = edges(g)
    values = list(thirds(g, k, b))
    same = sum(f[a] == f[b] for f in values)
    for other in (2, 1):
        pair = {0, other}
        hit = [(f, 3-other) for f in values
               if f[a] in pair and b in flood(f, e, a, pair)]
        even = sum(f[a] == f[b] for f, _ in hit)
        odd = len(hit) - even
        different = sum(f[a] == other for f in values)
        require(same-different == even-odd)
        require(len(values)+odd == even+3*different)
    require(hit or len(values) == 3 * same)
    c = span_sum(g, k, b)
    require((c - len(values)) % 3 == 0)
    print(sorted(k), len(values), same, len(hit), c, c % 3)
    return hit, c


def examine(g, x, i, k):
    e = edges(g)
    require([(v,w) for v,w in e if v in k and w in k] == [(x, i)])
    a,b = sorted(set(g[x]) & set(g[i]))
    hit, c = inspect(g, k, a, b)
    if hit:
        f,u = hit[0]
        block = flood(f, e-{(x,i)}, i, {u,3})
        require(x not in block)
        new = tuple(u+3-v if j in block else v for j,v in enumerate(f))
        validate(g, new)
        print("  ", "".join(map(str, f)), "swap", u, 3,
              sorted(block), "->", "".join(map(str,new)))
    return len(hit), c


if __name__ == "__main__":
    print("K    records   equal   white-red links   signed sum   mod 3")
    hit, c = inspect(SMALL, set(), 0, 3)
    require(not hit and c % 3 == 0)
    direct = sum((-1)**len(f) for f in subsets(sorted(edges(SMALL)))
                 if len(flood([0]*6, f, 3, {0})) == 6)
    require(direct == c)
    h, c = examine(G, 0, 1, {0,1,8,10,13})
    require(h == 0 and c % 3 == 0)
    h, c = examine(G, 0, 1, {0,1,9,11})
    require(h and c % 3)
    print("The order-11 example, edge 0--3")
    cases = set()
    for rest in subsets(sorted(set(range(len(OTHER))) - set(OTHER[0]) - set(OTHER[3]))):
        if any(j in OTHER[i] for i,j in combinations(rest,2)):
            continue
        k = rest | {0,3}
        h, c = examine(OTHER, 0, 3, k)
        require(c % 3 == 0)
        cases.add(bool(h))
    require(True in cases)
