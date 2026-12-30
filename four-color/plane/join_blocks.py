"""Two independent counts on two explicit sphere triangulations.

Run with Python 3.10 or later and assertions enabled. No Lean input is made.
The rotation strings are cyclic neighbour lists, one per vertex.
"""

from collections import Counter
from itertools import combinations

SMALL = "bcdefg,agfdc,abd,acbfe,adf,aedbg,afb"
LARGE = ("bcdef,afghc,abhid,acijke,adklf,aelmgb,bfmnh,bgn"
         "oic,chojd,diopk,djpqle,ekqmf,flqng,gmqpoh,hnpji,jonqk,kpnml")


def triangulation(text):
    ring = text.split(",")
    adj = {chr(97 + i): set(p) for i, p in enumerate(ring)}
    edges = Counter()
    incidence = {}
    for a, p in zip(adj, ring):
        assert len(adj[a]) == len(p) >= 3 and a not in adj[a]
        for b, c in zip(p, p[1:] + p[:1]):
            assert a in adj[b] and c in adj[b]
            edges["".join(sorted((a, b, c)))] += 1
            incidence.setdefault("".join(sorted(a + b)), []).append((a, b, c))
    assert all(t == 3 for t in edges.values())
    for (a, b, c), (i, j, k) in incidence.values():
        assert (a, b) == (j, i) and c != k
    assert len(adj) - len(incidence) + len(edges) == 2
    sides = {e: frozenset("".join(sorted(t)) for t in inc)
             for e, inc in incidence.items()}
    return adj, frozenset(edges), sides


def component(adj, start, remaining):
    found, todo = {start}, [start]
    while todo:
        fresh = adj[todo.pop()].intersection(remaining) - found
        todo.extend(fresh)
        found.update(fresh)
    return found


def connected_after(adj, k):
    for deleted in combinations(adj, k):
        rest = set(adj) - set(deleted)
        assert component(adj, min(rest), rest) == rest


def blocks(adj, chosen):
    keep = {i: set() for i in adj}
    for a, b in chosen:
        keep[a].add(b)
        keep[b].add(a)
    left = set(adj)
    while left:
        part = component(keep, min(left), left)
        yield part
        left -= part


def matchings(faces, sides):
    """Pair up triangles using one shared edge each."""
    if not faces:
        yield ()
        return
    abc = min(faces)
    for u, v in combinations(abc, 2):
        edge = u + v
        if sides[edge] <= faces:
            for tail in matchings(faces - sides[edge], sides):
                yield (edge,) + tail


def shortest(odd, adj):
    """At the size lower bound each odd vertex is used exactly once."""
    if not odd:
        yield ()
        return
    i = min(odd)
    for j in sorted(odd & adj[i]):
        for tail in shortest(odd - {i, j}, adj):
            yield (i + j,) + tail


def histogram(chosen, target):
    codes = [sum(1 << (ord(i) - 97) for i in e) for e in chosen]
    hits = Counter()

    def visit(index, residual, size):
        if residual.bit_count() > 2 * index:
            return
        if not index:
            assert not residual
            hits[size] += 1
            return
        visit(index - 1, residual, size)
        visit(index - 1, residual ^ codes[index - 1], size + 1)

    visit(len(chosen), target, 0)
    return hits


def vertex_count(adj, abc):
    # Order the vertices independently of the assignment.
    order = list(abc)
    while len(order) < len(adj):
        order.append(max(sorted(set(adj) - set(order)),
                         key=lambda x: len(adj[x].intersection(order))))
    colors = dict(zip(abc, (0, 1, 2)))

    def visit(index):
        if index == len(order):
            return 1
        u = order[index]
        choices = set(range(4)) - {colors[v] for v in adj[u] if v in colors}
        total = 0
        for c in choices:
            colors[u] = c
            total += visit(index + 1)
            del colors[u]
        return total

    return visit(3) * 24


def run(text, expected):
    adj, faces, sides = triangulation(text)
    connected_after(adj, 0)
    if text == LARGE:
        connected_after(adj, 4)
    odd = {x for x in adj if len(adj[x]) % 2}
    target = sum(1 << (ord(x) - 97) for x in odd)
    tight = list(shortest(odd, adj))
    assert tight
    pm = good = 0
    hits = Counter()
    for chosen in matchings(faces, sides):
        pm += 1
        sizes = histogram(chosen, target)
        parts = list(blocks(adj, chosen))
        valid = all(len(part & odd) % 2 == 0 for part in parts)
        assert bool(sizes) == valid
        if valid:
            # The kernel is the cycle space of the chosen primal edges.
            assert sum(sizes.values()) == 2 ** (len(chosen) - len(adj) + len(parts))
            good += 1
            hits.update(sizes)
    vertex = vertex_count(adj, min(faces))
    assert min(hits) == expected and 8 * sum(hits.values()) == vertex
    print(f"{len(adj)} vertices, {len(odd)} odd, {len(tight)} shortest joins")
    print(f"minimum {len(odd)//2}, minimum with a matching {min(hits)}")
    print(f"{pm} matchings, {good} pass, (M,H) by |H| {dict(sorted(hits.items()))}")
    print(f"{2*sum(hits.values())} Tait assignments, {vertex} vertex assignments")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please enable assertions.")
    run(SMALL, 4)
    run(LARGE, 8)
