"""Why temporarily merging two adjacent vertices can remove useful moves.

Finite counterexample to one proposed shortcut, independent of the Lean proof.
The lists below specify a spherical rotation system. Indices start at zero.
"""
from itertools import combinations
from mesh import read, validate, require


G = read("bcdef,afghc,abhid,acijke,adklf,aelmgb,bfmnh,bgnoic,chojd,"
         "diopk,djpqle,ekqmf,flqng,gmqpoh,hnpji,jonqk,kpnml")
# Contract 0--1, identify the two pairs of parallel edges. Keep cyclic order.
C = read("bcdefg,aghc,abhijd,acjke,adklf,aelmg,afmnhb,bgnic,chnoj,"
         "ciopkd,djple,ekpmf,flpong,gmoih,inmpj,jomlk")
# Delete vertex 0, leaving the neighbours in order 1,2,3,4,5.
D = [[v - 1 for v in r if v != 0] for r in G[1:]]
# Delete just the edge. Vertices 0 and 1 remain distinct.
E = [[j for j in row if {i, j} != {0, 1}] for i, row in enumerate(G)]
INITIAL = tuple(map(int, "0121323030210123"))


def normalized(c):
    labels = {}
    return tuple(labels.setdefault(x, len(labels)) for x in c)


def readings(g):
    # Use colours in order of first appearance, quotienting global renamings.
    c = []

    def recurse(used):
        if len(c) == len(g):
            yield tuple(c)
            return
        banned = {c[j] for j in g[len(c)] if j < len(c)}
        for k in range(min(4, used + 1)):
            if k not in banned:
                c.append(k)
                yield from recurse(max(used, k + 1))
                c.pop()
    yield from recurse(0)


def components(g, c, a, b):
    unseen = {i for i, k in enumerate(c) if k in (a, b)}
    while unseen:
        queue = [min(unseen)]
        unseen.remove(queue[0])
        for v in queue:
            for w in g[v]:
                if w in unseen:
                    unseen.remove(w)
                    queue.append(w)
        yield tuple(sorted(queue))


def moves(g, c):
    for a, b in combinations(range(4), 2):
        for part in components(g, c, a, b):
            nxt = normalized([k ^ a ^ b if i in part else k for i, k in enumerate(c)])
            validate(g, nxt)
            yield nxt, (a, b, part)


def orbit(g, c):
    queue = [c]
    via = {c: []}
    for u in queue:
        for v, step in moves(g, u):
            if v not in via:
                via[v] = via[u] + [(step, v)]
                queue.append(v)
    return via


def opening(c):
    # One Kempe exchange after splitting 0--1, before putting the edge back.
    lifted = (c[0],) + c
    validate(E, lifted)
    for b in range(4):
        if b == c[0]:
            continue
        part = next(p for p in components(E, lifted, c[0], b) if 0 in p)
        if 1 not in part:
            validate(G, [(k ^ c[0] ^ b) if i in part else k for i, k in enumerate(lifted)])
            return True
    return False


def room(c):
    return sorted(set(range(4)) - {c[i - 1] for i in G[0]})


def show(c):
    return "".join(map(str, c))


def main():
    merged = [set() for _ in C]
    for i, row in enumerate(E):
        merged[max(0, i - 1)].update(max(0, j - 1) for j in row)
    require(merged == list(map(set, C)))
    require(set(G[0]) & set(G[1]) == {2, 5})
    validate(C, INITIAL)
    validate(D, INITIAL)
    remaining = set(readings(C))
    table = []
    while remaining:
        start = INITIAL if INITIAL in remaining else min(remaining)
        choices = orbit(C, start)
        require(set(choices) <= remaining)
        remaining.difference_update(choices)
        table.append((len(choices), sum(opening(c) for c in choices)))
        if start == INITIAL:
            print("initial orbit on C", sorted(map(show, choices)))
            require(table[-1] == (6, 0))
    require(sorted(table) == [(1, 1), (1, 1), (6, 0), (24, 12)])
    print("C (size, one-exchange openings)", table)
    reachable = orbit(D, INITIAL)
    require(set(reachable) == set(readings(D)) and len(reachable) == 59)
    count = sum(bool(room(c)) for c in reachable)
    route, end = min(((p, c) for c, p in reachable.items() if room(c)),
                     key=lambda item: (len(item[0]), item[0]))
    require(count == 16 and len(route) == 3)
    print("D (size, immediate extensions)", (len(reachable), count))
    for step, c in route:
        print("exchange", step, "normalize", show(c))
    answer = (room(end)[0],) + end
    validate(G, answer)
    print("G validated", show(answer))


if __name__ == "__main__":
    main()
