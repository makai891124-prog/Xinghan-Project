"""Dot placement on a simple subcubic graph of disk variables.

No Tait assignment or orientation enumeration is used for construction.
A cyclic order is needed only for a specific spherical movie.
"""
from heapq import heapify, heappop, heappush
from collections import Counter, deque
from dataclasses import dataclass

from foam import check, forms, faces, adjacent, Certificate


def graph(rows, bound=3):
    """Vertex names 0..n-1. Validate before collapsing lists to sets."""
    g = {}
    for v, row in enumerate(rows):
        nbrs = set(row)
        check(len(nbrs) == len(row) and v not in nbrs, 'not a simple graph')
        check(all(type(w) is int for w in row), 'expected integer names')
        check(bound is None or len(row) <= bound, 'degree exceeds bound')
        g[v] = nbrs
    check(all(v in g.get(w, ()) for v in g for w in g[v]), 'asymmetry')
    return g


def fork(g, root):
    """All remaining degrees are three. Grow an induced path at one end."""
    path = [root]
    seen = {root}
    while True:
        x = path[-1]
        outsiders = sorted(g[x] - seen)
        climb = next((v for v in outsiders if g[v] & seen == {x}), None)
        if climb is None:
            break
        path.append(climb)
        seen.add(climb)
    y, z = outsiders
    tail = path[:-1]
    p = tail[-1]
    for v in (y, z):
        if g[v] <= seen:
            return 'all-in', tuple(path), v
    if z not in g[y]:
        return 'apart', tuple(tail + [y, z]), x
    # Both have one internal neighbor besides x. Grow from p towards the first.
    first, = g[y] - {x, z}
    second, = g[z] - {x, y}
    if first != second:
        start = tail[::-1]
        i, j = start.index(first), start.index(second)
        if i > j:
            i, j, y, z = j, i, z, y
        return 'prefix', tuple(start[:i+1] + [y, z]), x
    if first == p:
        raise ValueError('K4 component')
    return 'shared', (x, z, first), y


@dataclass(frozen=True)
class Plan:
    # One block is (reason, ordered tree, closing disk). Low moves have empty trees.
    blocks: tuple
    dots: tuple


def place(rows):
    """Choose the positions and an independently checkable deletion record."""
    g = graph(rows)
    dots = [0]*len(g)
    todo = [(len(r), v) for v, r in g.items()]
    heapify(todo)
    blocks = []
    while g:
        n, x = heappop(todo)
        if x not in g or n != len(g[x]):
            continue
        if n < 3:
            dots[x] = 2 - n
            block = ('low', (), x)
        else:
            block = fork(g, x)
            dots[block[2]] = 1
        blocks.append(block)
        for u in block[1] + (block[2],):
            for v in g.pop(u):
                g[v].remove(u)
                heappush(todo, (len(g[v]), v))
    return Plan(tuple(blocks), tuple(dots))


def verify_plan(rows, plan):
    """Replay local counts. No path search, polynomials or known colors."""
    g = graph(rows)
    vcount = len(g)
    edges = sum(map(len, g.values()))//2
    check(len(plan.dots) == vcount, 'missing dots')
    check(all(type(i) is int and i in (0, 1, 2) for i in plan.dots), 'bad dot')
    check(sum(plan.dots) + edges == 2*vcount, 'wrong degree')
    for reason, tree, x in plan.blocks:
        check(type(x) is int and x in g, 'missing closer')
        if not tree:
            check(reason == 'low' and len(g[x]) + plan.dots[x] == 2, 'bad low move')
        else:
            # Only trivalence inside the block is needed for this inference.
            check(len(g[x]) == 3 and plan.dots[x] == 1, 'invalid closing disk')
            old = set()
            for u in tree:
                check(type(u) is int and u in g and u not in old and u != x, 'bad growth')
                check(len(g[u]) == 3 and plan.dots[u] == 0, 'invalid tree disk')
                check(len(g[u] & old) == int(bool(old)), 'not an induced tree')
                old.add(u)
            check(g[x] <= old, 'not three contacts')
        for u in tree + (x,):
            for v in g.pop(u):
                g[v].remove(u)
    check(not g, 'unfinished plan')
    return True


def rotation(web):
    """Use the input web as H if each pair of vertices has at most one edge."""
    faces(web)
    ends = {}
    for u, star in enumerate(web):
        for e in star:
            ends[e] = ends.get(e, 0) + u
    rows = tuple(tuple(ends[e]-u for e in star) for u, star in enumerate(web))
    graph(rows)
    return rows


def expand(rows):
    """One rung per edge, one side per directed corner."""
    g = graph(rows, None)
    check(len(g) >= 2 and all(g.values()), 'at least one edge, no isolated vertices')
    darts = [(u, v) for u in g for v in sorted(g[u])]
    rung = {e: i for i, e in enumerate(e for e in darts if e[0] < e[1])}
    corner = {e: i+len(rung) for i, e in enumerate(darts)}
    prev = {(u, v): row[i-1] for u, row in enumerate(rows) for i, v in enumerate(row)}
    web = tuple((rung[min(u,v), max(u,v)], corner[u,v], corner[v,prev[v,u]])
                for u, v in darts)
    faces(web)
    return web, rung, corner

def trim_order(rows, rung):
    """Keep a spanning tree, then strip it from the leaves."""
    tree = []
    seen = {0}
    queue = deque([0])
    while queue:
        u = queue.popleft()
        for v in rows[u]:
            if v not in seen:
                seen.add(v)
                tree.append(rung[min(u,v),max(u,v)])
                queue.append(v)
    check(len(seen) == len(rows), 'not connected')
    return tuple(sorted(set(rung.values())-set(tree)) + tree[::-1])


def unzip(web, e):
    """The specified instance of foam.reductions. Preserve physical edge names."""
    j, i = (j for j, t in enumerate(web) if e in t)
    a, b = adjacent(web[i], e)
    c, d = adjacent(web[j], e)
    check(a != c and b != d, 'rung has coincident strands')
    name = {a: min(a,d), d: min(a,d), b: min(b,c), c: min(b,c)}
    rest = tuple(tuple(name.get(f, f) for f in t) for k, t in enumerate(web) if k not in (i, j))
    return ('zip', e, a, d, b, c), rest


def movie_for(rows):
    """Actual spherical movie; inspect every intermediate rotation."""
    web, rung, corner = expand(rows)
    current = web
    path = []
    for e in trim_order(rows, rung):
        move, current = unzip(current, e)
        faces(current)
        path.append(move)
    check(not current, 'unfinished movie')
    seeds, factors, labels = forms(path)
    check(len(seeds) == len(rows), 'disk count')
    ix = {u: labels[corner[u,row[0]]] for u, row in enumerate(rows)}
    check(set(ix.values()) == {1 << i for i in range(len(rows))}, 'disks not distinct')
    check(all(labels[e] == ix[u] for (u,v),e in corner.items()), 'corner mismatch')
    check(all(labels[e] == ix[u]^ix[v] for (u,v),e in rung.items()), 'rung mismatch')
    check(Counter(factors) == Counter(ix[u]^ix[v] for u,v in rung), 'auxiliary graph changed')
    return web, tuple(path), tuple(ix[i].bit_length()-1 for i in range(len(rows)))


def build(rows):
    """Return physical edge addresses for dots on the boundary of each disk."""
    plan = place(rows)
    verify_plan(rows, plan)
    net, path, ix = movie_for(rows)
    seeds = forms(path)[0]
    dots = [0]*len(rows)
    for v, count in enumerate(plan.dots):
        dots[ix[v]] = count
    locations = tuple(e for e, count in zip(seeds, dots) for _ in range(count))
    return plan, net, Certificate(path, tuple(dots)), locations

def cut_corners(ts):
    """Work in the actual edge names of spheres.truncate, including its orientation."""
    import spheres
    h = spheres.dual(ts)
    rows = rotation(h)
    web, rung, corner = expand(rows)
    arcs = spheres.oriented(ts)
    net = spheres.truncate(ts)
    side = {e: i+len(rung) for i,e in enumerate(sorted(arcs))}
    names = {}
    for i, tri in enumerate(ts):
        for idx, (a,b) in enumerate(spheres.boundary(tri)):
            j = arcs[b,a]
            k = tri[(idx+2)%3]
            names[rung[min(i,j),max(i,j)]] = h[i][idx]
            names[corner[i,j]] = side[b,k]
    check(len(set(names.values())) == len(names) == 3*len(rung), 'not bijective')
    check(Counter(net) == Counter((names[a],names[c],names[b]) for a,b,c in web),
          'the two rotations should be mirror images')
    plan = place(rows)
    verify_plan(rows, plan)
    current, path = net, []
    for e in trim_order(rows, rung):
        move, current = unzip(current, names[e])
        faces(current)
        path.append(move)
    check(not current, 'incomplete spherical movie')
    seeds, factors, labels = forms(path)
    ix = {u: labels[names[corner[u,row[0]]]] for u,row in enumerate(rows)}
    check(len(seeds) == len(ix) and set(ix.values()) == {1<<i for i in ix}, 'bad disks')
    check(all(labels[names[e]] == ix[u] for (u,v),e in corner.items()), 'wrong corner')
    check(all(labels[names[e]] == ix[u]^ix[v] for (u,v),e in rung.items()), 'wrong rung')
    check(Counter(factors) == Counter(ix[u]^ix[v] for u,v in rung), 'edge missing')
    dots = [0]*len(rows)
    for u, count in enumerate(plan.dots):
        dots[ix[u].bit_length()-1] = count
    locations = tuple(names[corner[u,rows[u][0]]] for u,n in enumerate(plan.dots) for _ in range(n))
    check(Counter(labels[e] for e in locations) == Counter({
        1<<i: n for i,n in enumerate(dots) if n}), 'bad location')
    return plan, net, Certificate(tuple(path), tuple(dots)), locations
