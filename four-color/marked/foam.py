"""Degree-zero doubles of movies using cups, triangle expansions and zips.

This is a sufficient certificate for a restricted family of planar movies.
All input triples give one consistent cyclic rotation. A certificate is checked
on the given graph, not on its Tait colorings. No search failure is a disproof.
The test module check_foam.py contains a separate rational-function audit.
"""
from __future__ import annotations
from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations
from operator import xor
from functools import reduce
import json

Star = tuple[int, int, int]
Rotation = tuple[Star, ...]
Move = tuple  # ('zip', e, a, d, b, c) or ('tri', a, z, b, x, c, y)

DODECA = tuple(map(tuple, [
    [0, 10, 9], [0, 11, 1], [1, 2, 12], [2, 13, 3], [3, 4, 14],
    [4, 15, 5], [5, 6, 16], [6, 17, 7], [7, 8, 18], [8, 19, 9],
    [28, 10, 20], [29, 21, 11], [20, 12, 22], [21, 23, 13], [22, 14, 24],
    [23, 25, 15], [24, 16, 26], [25, 27, 17], [18, 28, 26], [19, 27, 29]]))

THETA = ((0, 1, 2), (0, 2, 1))
TETRA = ((0, 2, 1), (0, 3, 4), (1, 5, 3), (2, 4, 5))


def check(ok, message):
    if not ok:
        raise ValueError(message)


def adjacent(t: Star, e: int) -> tuple[int, int]:
    i = t.index(e)
    return t[(i+1) % 3], t[(i+2) % 3]


def faces(vs: Rotation):
    """Orbits of crossing an edge and turning to the next port. No loops here."""
    pos = defaultdict(list)
    for i, t in enumerate(vs):
        check(len(t) == len(set(t)) == 3, 'need loop-free trivalent vertices')
        for e in t:
            check(type(e) is int and e >= 0, 'nonnegative integer edge names required')
            pos[e].append(i)
    turns, connections = {}, [[] for _ in vs]
    for e, pair in pos.items():
        check(len(pair) == 2, 'a closed web uses every edge twice')
        u, v = pair
        turns[u, e] = (v, adjacent(vs[v], e)[0])
        turns[v, e] = (u, adjacent(vs[u], e)[0])
        connections[u].append(v)
        connections[v].append(u)
    rings = []
    while turns:
        d = start = next(iter(turns))
        orbit = []
        while d in turns:
            orbit.append(d[1])
            d = turns.pop(d)
        check(d == start, 'bad face permutation')
        rings.append(tuple(orbit))
    if vs:
        seen, stack = set(), [0]
        while stack:
            i = stack.pop()
            if i not in seen:
                seen.add(i)
                stack.extend(connections[i])
        # Restrict this implementation to connected nonempty remainders.
        # Trivial circles created by zips are capped as soon as they appear.
        check(len(seen) == len(vs), 'disconnected remainder outside this checker')
        check(len(vs) - len(pos) + len(rings) == 2, 'rotation is not on the sphere')
    return rings


def reductions(vs: Rotation):
    """Contract a facial triangle, or remove a rung, smoothing both of its sides."""
    triangles = {frozenset(r) for r in faces(vs) if len(r) == len(set(r)) == 3}
    if triangles:
        for i, j, h in combinations(range(len(vs)), 3):
            v, u, w = vs[i], vs[j], vs[h]
            q = set(v) & set(u), set(u) & set(w), set(w) & set(v)
            if not all(len(t) == 1 for t in q):
                continue
            a, b, c = (next(iter(t)) for t in q)
            if frozenset((a, b, c)) not in triangles:
                continue
            x, y, z = (set(v)-{a, c}).pop(), (set(u)-{a, b}).pop(), (set(w)-{b, c}).pop()
            if len({x, y, z}) != 3:
                continue
            new = (x, y, z) if adjacent(v, x) == (a, c) else (x, z, y)
            rest = tuple(t for k, t in enumerate(vs) if k not in (i, j, h)) + (new,)
            yield ('tri', a, z, b, x, c, y), rest
    at = {}
    for i, v in enumerate(vs):
        for e in v:
            if e not in at:
                at[e] = i
                continue
            j = at[e]
            a, b = adjacent(v, e)
            c, d = adjacent(vs[j], e)
            if a == c or b == d:
                continue  # two incoming wires would coincide
            rename = {a: min(a, d), d: min(a, d), b: min(b, c), c: min(b, c)}
            rest = tuple(tuple(rename.get(f, f) for f in t) for k, t in enumerate(vs) if k not in (i, j))
            if any(len(set(t)) != 3 for t in rest):
                continue
            yield ('zip', e, a, d, b, c), rest


def forms(path: tuple[Move, ...]):
    """Return caps, saddle factors and boundary labels as XOR masks of caps."""
    labels, factors, seeds = {}, [], []
    for m in reversed(path):
        if m[0] == 'zip':
            _, e, a, d, b, c = m
            for t, u in ((a, d), (b, c)):
                if t == u:
                    check(t not in labels, 'reused disk')
                    labels[t] = 1 << len(seeds)
                    seeds.append(t)
                else:
                    labels[t] = labels[u] = labels[min(t, u)]
            labels[e] = labels[a] ^ labels[b]
            factors.append(labels[e])
        else:
            _, a, z, b, x, c, y = m
            labels[a], labels[b], labels[c] = labels[z], labels[x], labels[y]
    return seeds, factors, labels


def indices(mask):
    return (i for i in range(mask.bit_length()) if mask >> i & 1)


def truncated(factors: list[int]):
    """Multiply over F2 modulo X_i^3. Two bits store each exponent 0,1,2."""
    terms = {0}
    for f in factors:
        new = set()
        for i in indices(f):
            new ^= {t + (1 << (2*i)) for t in terms if ((t >> (2*i)) & 3) < 2}
        terms = new
        if not terms:
            break
    return terms


def mark(path):
    seeds, factors, _ = forms(path)
    if len(factors) > 2*len(seeds):
        return None
    terms = truncated(factors)
    if not terms:
        return None
    def complement(t):
        return tuple(2-((t >> (2*i)) & 3) for i in range(len(seeds)))
    return min(map(complement, terms), key=lambda d: (d.count(2), d))


@dataclass(frozen=True)
class Certificate:
    steps: tuple[Move, ...]
    dots: tuple[int, ...]


def verify(vs: Rotation, cert: Certificate) -> dict:
    original = vs
    n = len(vs)
    trace = []
    for step in cert.steps:
        rings = faces(vs)
        trace.append(sorted(map(len, rings)))
        next_graph = dict(reductions(vs)).get(step)
        check(next_graph is not None, 'invalid reduction')
        vs = next_graph
    check(not vs, 'incomplete movie')
    seeds, factors, labels = forms(cert.steps)
    check(set(labels) == {e for t in original for e in t}, 'wrong boundary')
    check(all(reduce(xor, (labels[e] for e in v)) == 0 for v in original), 'bad linear boundary')
    check(len(seeds) == len(cert.dots), 'wrong dot tuple')
    check(all(type(d) is int and 0 <= d <= 2 for d in cert.dots), 'invalid dots')
    zips = len(factors)
    tri = len(cert.steps)-zips
    check(2*(zips+tri) == n, 'incorrect vertex total')
    check(zips + sum(cert.dots) == 2*len(seeds), 'closed degree must vanish')
    terms = truncated(factors)
    target = sum((2-d) << (2*i) for i, d in enumerate(cert.dots))
    check(target in terms, 'the required coefficient is zero')
    return dict(vertices=n, rotation=original, face_lengths=trace, reductions=cert.steps,
                triangles=tri, zips=zips, disks=seeds, dots=cert.dots, factors=factors,
                boundary_masks=[(k, labels[k]) for k in sorted(labels)], terms=len(terms),
                target=[2-d for d in cert.dots], degree=0, evaluation=1)


def find(vs: Rotation, limit=1000):
    """Depth first on geometric operations only. Returns (certificate or None, visited).
    A limit or absence of a certificate says nothing about existence of Tait states.
    """
    faces(vs)
    visited = 0
    def go(graph, path):
        nonlocal visited
        if visited >= limit:
            return None
        visited += 1
        if not graph:
            d = mark(path)
            return None if d is None else Certificate(path, d)
        def cost(item):
            m = item[0]
            return -1 if m[0] == 'tri' else int(m[2] != m[3]) + int(m[4] != m[5])
        for move, rest in sorted(reductions(graph), key=cost):
            try:
                faces(rest)
            except ValueError:
                continue
            out = go(rest, path+(move,))
            if out is not None:
                return out
            if visited >= limit:
                break
        return None
    answer = go(vs, ())
    if answer is not None:
        verify(vs, answer)
    return answer, visited


if __name__ == '__main__':
    sol, visited = find(DODECA)
    check(sol is not None, 'no certificate found')
    print(json.dumps(dict(visited=visited, **verify(DODECA, sol)), indent=2))
