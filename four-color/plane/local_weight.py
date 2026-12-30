"""Finite diagnostic only. Not part of the classification-free Lean route.

Read signed integer weights, generate all labelled cyclic twenty-frame
words from both pulse rules, and test every unordered legal triangle.
No optimiser, graph generator, network connection or floating point.
Use Python 3.10+ and run with python -B local_weight.py.
"""
from itertools import combinations, pairwise
from pathlib import Path

from mesh import check, require
from relay import allows, movie, patch, verify
from twelve import build, subdivide


def mask(row):
    return sum((colour == 2) << i for i, colour in enumerate(row))


def rot(x, n):
    return ((x << n) | (x >> (20 - n))) & ((1 << 20) - 1)


def backwards(x):
    return int(f"{x:020b}"[::-1], 2)


def words():
    out = {}

    def visit(row):
        if len(row) == 20:
            if allows(row[-1], row[0]):
                m = mask(row)
                require(m not in out)
                out[m] = row
            return
        for v in range(4):
            if not row or allows(row[-1], v):
                visit(row + (v,))

    visit(())
    require(len(out) == 2090)
    return out


def weights(adj, path):
    vals = {}
    seeds = path.read_text(encoding="ascii").splitlines()
    require(len(seeds) == 469)

    def put(a, b, w):
        require(b in adj[a] and w != 0)
        require(vals.setdefault((a, b), w) == w)

    for line in seeds:
        a, b, w = map(int, line.split())
        require(0 <= min(a, b) <= max(a, b) < 1 << 20)
        for i in range(20):
            u, v = rot(a, i), rot(b, i)
            for x, y in ((u, v), (backwards(v), backwards(u))):
                put(x, y, w)
                put(y, x, -w)
    return vals


def clash(x, y):
    """Transfers in either direction over the ten unordered pairs of frames."""
    return (x & rot(y, 10)).bit_count()


def standard_rim():
    return [mask([int("10203"[(i-2*t) % 5]) for t in range(20)]) for i in range(5)]


def verify_weights(path):
    records = words()
    adj = {x: set() for x in records}
    for a, b in combinations(records, 2):
        if all(i != j for i, j in zip(records[a], records[b])):
            adj[a].add(b)
            adj[b].add(a)
    prop = weights(adj, path)
    price = {}
    rotor = {m for m in records if any(all(records[m][j] == 2 for j in range(i, 20, 4))
                                       for i in range(4))}
    require(rotor == {sum(1 << j for j in range(i, 20, 4)) for i in range(4)})
    for x, ns in adj.items():
        for y in ns:
            require(prop.get((x, y), 0) == -prop.get((y, x), 0))
            price[x, y] = (12 if (x in rotor) != (y in rotor) else 5) * clash(x, y)
    rim = standard_rim()
    for x, y in pairwise(rim + rim[:1]):
        require(prop[x, y] == 48 and price[x, y] == 0)
    count = 0
    for x, ns in adj.items():
        for y in ns:
            if x >= y:
                continue
            for z in ns.intersection(adj[y]):
                if y >= z:
                    continue
                sides = [(x, y), (y, z), (z, x)]
                value = sum(prop.get(e, 0) for e in sides)
                cost = sum(price[e] for e in sides)
                require(abs(value) <= 2 * cost, (x, y, z, value, cost))
                count += 1
    require(count == 175364)
    print(len(records), "words,", len(price)//2, "legal pairs,", count, "legal triples")
    return prop, price, rotor


def disk(data, base, prop, price, rotor):
    verify(data, base)
    x, rows = data["hole"], data["hues"]
    m = [mask(col) for col in zip(*rows)]
    require([m[v] for v in data["rim"]] == standard_rim())
    edges = [(a, b) for a, ns in enumerate(data["graph"]) for b in ns if a < b and x not in (a, b)]
    require(set(edges) == set(data["edges"]))
    t = sum(clash(m[a], m[b]) for a, b in edges)
    s = sum(price[m[a], m[b]] for a, b in edges)
    u = sum(v != x and m[v] in rotor for v in range(len(m)))
    direct = sum(rows[i][a] == rows[i+10][b] == 2 for i in range(10)
                 for j, k in edges for a, b in ((j, k), (k, j)))
    require(t == direct)
    net = charge = 0
    for face in check(data["graph"]):
        if x in face:
            continue
        for a, b in pairwise(face + face[:1]):
            net += prop.get((m[a], m[b]), 0)
            charge += price[m[a], m[b]]
    require(abs(net) == 240 and charge == 2*s and 240 <= 4*s)
    require(t >= 5 and (u or t >= 12))
    print(f"{len(m)} vertices, {u} four-step sites, {t} transfers, weight {s}")
    return t, s


if __name__ == "__main__":
    table = verify_weights(Path(__file__).with_name("edge-weights.txt"))
    base = movie()
    require(disk(base, base, *table) == (5, 60))
    require(disk(build(base), base, *table) == (12, 60))
    require(disk(subdivide(base), base, *table)[0] == 6)
    require(disk(patch(base), base, *table)[0] == 33)
    print("PASS. Exact local table for periodic twenty-frame records, not a proof of 4CT.")
