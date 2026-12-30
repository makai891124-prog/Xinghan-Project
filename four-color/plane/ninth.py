"""Recompute the ratios for a path, a double wheel and a degree-five hole.
No search or statistic from this file is used by Lean. Python 3.10+.
"""
from collections import Counter, deque
from itertools import permutations

from kempe17 import G
from projection import labels, component
from mesh import read, require

LINE = [[1], [0, 2], [1, 3], [2], []]
# Delete the vertex 0 to expose the rim. Vertex 6 is a second apex.
DOUBLE = read("bcdef,afgc,abgd,acge,adgf,aegb,bfedc")


def routes(g, f, a, b):
    return [u for u in range(4)
            if u != f[a] and b in component(g, f, (u, f[a]), a)]


def end_moves(g, f, a, c, d, b):
    for j in (a, b):
        for k in range(4):
            if k == f[j]:
                continue
            block = component(g, f, (k, f[j]), j)
            if c in block or d in block:
                continue
            yield tuple(k + f[j] - v if i in block else v
                        for i, v in enumerate(f)), (j, k, sorted(block))


def name_slice(words, c, d):
    # 4 represents the hole. Keep both names for the remaining two shades.
    out = set()
    for f in words:
        extra = set(range(4)) - {f[c], f[d]}
        for l, r in permutations(extra):
            rename = {4: 4, f[c]: 0, f[d]: 1, l: 2, r: 3}
            out.add(tuple(rename[v] for v in f))
    require(len(out) == sum(1 if len(set(f)-{4}) == 2 else 2 for f in words))
    return out


def show(f):
    return ''.join('-' if c == 4 else str(c) for c in f)


def location(g, words, index, verbose=False):
    a, c, d, b = index
    part = name_slice(words, c, d)
    links = {f for f in part if routes(g, f, a, b)}
    cell = Counter((f[a], f[b]) for f in part)
    require(cell[1, 0]+cell[2, 3] == cell[1, 3]+cell[2, 0])
    require(cell[1, 0]+cell[3, 2] == cell[1, 2]+cell[3, 0])

    # Distance to any success using only switches allowed in EndReach.
    # The graph of the moves is undirected by involutivity.
    queue = deque(sorted(links))
    dist = {f: 0 for f in queue}
    step = {}
    adj = {}
    while queue:
        f = queue.popleft()
        adj[f] = []
        for y, (j, k, block) in end_moves(g, f, *index):
            require(y in part and f[c] == y[c] and f[d] == y[d])
            adj[f].append(y)
            if y not in dist:
                step[y] = (j, f[j], block, f)
                dist[y] = dist[f] + 1
                queue.append(y)
    require(len(dist) == len(part) and max(dist.values()) <= 6*len(g)+3)

    pending = set(part)
    orbits = Counter()
    while pending:
        f = min(pending)
        seq = [f]
        pending.remove(f)
        for u in seq:
            for y in adj[u]:
                if y in pending:
                    pending.remove(y)
                    seq.append(y)
        h = sum(i in links for i in seq)
        require(9*h >= len(seq))
        orbits[len(seq), h] += 1

    print(index, "fixed middle", len(links), "/", len(part), "distances",
          sorted(Counter(dist.values()).items()))
    if verbose:
        print("cells", [[cell[i,j] for j in (0,2,3)] for i in (1,2,3)])
        print("orbits ((size, hits), count)", sorted(orbits.items()))
        start = max(sorted(part), key=dist.get)
        print("start", show(start))
        while start not in links:
            j, k, block, end = step[start]
            require((end, (j, k, block)) in list(end_moves(g, start, *index)))
            print("  from", j, "swap", start[j], k, block, "->", show(end))
            start = end
        print("  pair", start[a], routes(g, start, a, b)[0])
    return len(links), len(part)


if __name__ == "__main__":
    require(location(LINE, labels(LINE, 4), (0,1,2,3), True) == (1,9))
    for g in (DOUBLE,G):
        words = labels(g,0)
        rim = g[0]*2
        good = sum(len({f[i] for i in g[0]}) == 3 for f in words)
        print("order", len(g), "without global names", len(words), "extendible", good)
        for j in range(5):
            u, v = location(g, words, tuple(rim[j+1:j+5]), j==0)
            if g == DOUBLE:
                require(5*u == 3*v and good == len(words))
            else:
                require((u,v) == (2*[43,43,37,43,41][j],118))
