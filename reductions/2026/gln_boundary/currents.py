"""Exact signed-height method on one finite trivalent side.

Select the flat slot at every vertex. The other slots are opposite.
An unmarked wire transmits opposite signs. A marked wire fixes each
nonflat end. A free cycle has two orientations, cancelling in GF(4).
No graph colouring is supplied as input.
"""
from __future__ import annotations
from collections import Counter, defaultdict
from itertools import product
from seam import require, transform, times, power, words
from strips import Diagram, evaluate


def incidences(g):
    g.audit()
    line = defaultdict(list)
    for v, row in enumerate(g.stars):
        for i, e in enumerate(row):
            line[e].append((v, i))
    return line


def flats(g, line, d):
    """Generate layouts, pruning only determined flat/nonflat conditions."""
    choices = [set(range(3)) for _ in g.stars]
    for edge, digit in zip(g.ports, d, strict=True):
        v, i = line[edge][0]
        if digit == 1:
            choices[v] &= {i}
        else:
            choices[v].discard(i)
    ports = set(g.ports)
    local = [[] for _ in g.stars]
    for e, ends in line.items():
        if e not in ports:
            (v, i), (w, j) = sorted(ends)
            local[w].append((v, i, j, g.dots[e]))
    state = []
    def visit():
        w = len(state)
        if w == len(choices):
            yield tuple(state)
            return
        for f in sorted(choices[w]):
            state.append(f)
            if all((state[v] == i) == (f == j) if not dot
                   else not (state[v] == i and f == j)
                   for v, i, j, dot in local[w]):
                yield from visit()
            state.pop()
    yield from visit()


def orient(g, line, d, flat):
    """Return the number of completions and one, or None if inconsistent."""
    links = defaultdict(list)
    pins = {}
    for v, f in enumerate(flat):
        h, j = (v, (f+1) % 3), (v, (f+2) % 3)
        links[h].append(j)
        links[j].append(h)
    for e, digit in zip(g.ports, d, strict=True):
        if digit != 1:
            pins[line[e][0]] = 1 - digit
    for e, ends in line.items():
        if len(ends) == 1:
            continue
        live = [(v, i) for v, i in ends if flat[v] != i]
        a = g.dots[e]
        if a:
            sign = (1 if len(live) == 2 else -1) * (3 - 2*a)
            for u in live:
                pins[u] = sign
        elif live:
            x, y = live
            links[x].append(y)
            links[y].append(x)
    signs = {}
    free = 0
    for start in links:
        if start in signs:
            continue
        todo, local = [start], {start: 1}
        forced = None
        while todo:
            u = todo.pop()
            if u in pins:
                f = pins[u] * local[u]
                if forced is not None and forced != f:
                    return None
                forced = f
            for v in links[u]:
                if v not in local:
                    todo.append(v)
                    local[v] = -local[u]
                elif local[v] != -local[u]:
                    return None
        if forced is None:
            free += 1
            forced = 1
        signs.update({q: a * forced for q, a in local.items()})
    return 1 << free, tuple(tuple(signs.get((v, i), 0) for i in range(3))
                            for v in range(len(g.stars)))


def verify_solution(g, d, h, all_cuts=False):
    line = incidences(g)
    require(len(h) == len(g.stars) and all(sorted(t) == [-1, 0, 1] for t in h), 'orientation')
    for e, dot in zip(g.ports, d, strict=True):
        v, i = line[e][0]
        require(h[v][i] + dot == 1, 'boundary sign')
    high = []
    for e, ends in line.items():
        if len(ends) == 2:
            k = sum(h[v][i] for v, i in ends) + g.dots[e]
            require(k in (0, 3), 'wire charge')
            if k == 3:
                require(g.dots[e], 'jump on an unmarked edge')
                high.append(e)
    require(sum(g.dots)+sum(d) == len(d)+3*len(high), 'integer budget')
    if all_cuts:
        for mask in range(1 << len(h)):
            net = flow = width = 0
            for e, ends in line.items():
                inside = [q for q in ends if mask & (1 << q[0])]
                if not inside:
                    continue
                if len(inside) < len(ends):
                    v, i = inside[0]
                    width += 1
                    flow += h[v][i]
                elif len(ends) == 1:
                    net += 1 - d[g.ports.index(e)]
                else:
                    net += (3 if e in high else 0) - g.dots[e]
            require(net+flow == 0 and abs(net) <= width, 'cut equation')
    return tuple(high)


def count_layouts(g, d, *, all_cuts=False):
    require(len(d) == len(g.ports) and all(a in range(3) for a in d), 'boundary test')
    line = incidences(g)
    hist = Counter()
    for layout in flats(g, line, d):
        sol = orient(g, line, d, layout)
        if sol is None:
            continue
        count, ht = sol
        verify_solution(g, d, ht, all_cuts)
        hist[count] += 1
    return dict(orientations=sum(a*b for a, b in hist.items()),
                rigid=hist[1], ambiguous=sum(hist.values())-hist[1],
                parity=hist[1] % 2, by_multiplicity=dict(sorted(hist.items())))


def twisted(g):
    """Direct independent colour calculation with the mandatory product x_i^2."""
    f, _ = evaluate(g)
    k = len(g.ports)
    return transform([times(f.get(x, 0), power(times(*x), 2)) for x in words(k)], k)


def clean(g):
    """Repeat deterministic passes until no new marked edge is introduced. At a deficient triple add the same residue
    to all three edges, avoiding zero and never unmarking another edge.
    No loop is allowed by the executable diagram type.
    """
    require(not g.ports, 'closed graph required')
    g.audit()
    dots = list(g.dots)
    while True:
        zeros = dots.count(0)
        for row in g.stars:
            used = {dots[e] for e in row}
            if 0 in used and len(used) < 3:
                move = next(t for t in (1, 2) if -t % 3 not in used)
                for e in row:
                    dots[e] = (dots[e]+move) % 3
        if dots.count(0) == zeros:
            break
        require(dots.count(0) < zeros, 'normalization must progress')
    out = Diagram(g.stars, (), tuple(dots))
    for row in out.stars:
        labels = {dots[e] for e in row}
        require(0 not in labels or len(labels) == 3, 'not normalized')
    return out


def blind(g, budget=None):
    """Complete closed-input search by default. Every candidate is normalized
    before testing. The optional integer budget gives an inconclusive stop.
    """
    require(not g.ports, 'closed graph required')
    g.audit()
    tested = 0
    seen = set()
    # Total degree must vanish modulo 3. Complementing every dot gives
    # the square of an answer in {0,1}.
    for a in product(range(3), repeat=len(g.dots)):
        if sum(a) % 3 or next((t for t in a if t), 1) == 2:
            continue
        h = clean(Diagram(g.stars, (), a))
        if h.dots in seen:
            continue
        if budget is not None and tested >= budget:
            return dict(status='inconclusive', tested=tested)
        seen.add(h.dots)
        tested += 1
        stats = count_layouts(h, ())
        require(not stats['ambiguous'], 'a clean layout cannot be ambiguous')
        if stats['parity']:
            require(evaluate(h)[0] == {(): 1}, 'independent contraction')
            return dict(status='witness', tested=tested, dots=h.dots, **stats)
    return dict(status='exhausted', tested=tested)


def tetrahedron(a=(0,)*6):
    return Diagram([(0, 1, 2), (0, 4, 3), (1, 3, 5), (2, 5, 4)], (), tuple(a))


if __name__ == '__main__':
    for dots in [(0,)*6, (1, 2, 0, 0, 0, 0), (1, 1, 1, 1, 1, 1)]:
        graph = tetrahedron(dots)
        result = count_layouts(graph, (), all_cuts=True)
        require(result['parity'] == twisted(graph)[0], 'closed graph disagreement')
        print(dots, result)
