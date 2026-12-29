"""A real rotation system and an independent vertex-by-vertex evaluator.

The evaluator only knows local "all three different" and one dot exponent
per edge. It never calls the four-rung identities. Use --graph to export
the whole marked trivalent graph in Xinghan's edge-id format.
"""
from __future__ import annotations
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import permutations
import argparse
import json

from seam import COLOURS, MUL, charge, first, mark, power, require, times, words


@dataclass
class Diagram:
    stars: list[tuple[int, int, int]]
    ports: tuple[int, ...]
    dots: tuple[int, ...]

    def audit(self):
        counts = Counter(e for row in self.stars for e in row)
        require(all(len(row) == len(set(row)) == 3 for row in self.stars), 'trivalent incidences')
        require(set(counts) == set(range(len(self.dots))), 'edge names')
        require(len(self.ports) == len(set(self.ports)), 'distinct ports')
        require(set(self.ports) <= set(counts), 'missing port')
        require(all(d in (0, 1, 2) for d in self.dots), 'exponents')
        port_set = set(self.ports)
        require(all(c == 2 - int(e in port_set) for e, c in counts.items()), 'edge multiplicity')
        require(all(not self.dots[e] for e in self.ports), 'dots on an open port')


def cap(digits):
    """Build one fixed planar shape for k>=3. Only the internal dots vary."""
    k = len(digits)
    require(k >= 3 and all(d in range(3) for d in digits), 'specify k>=3 digits 0,1,2')
    dots = [0]
    stars = []
    wires = [0, 0]  # initially the two ends of one edge

    def fresh():
        dots.append(0)
        return len(dots) - 1

    def rung(idx, t, left, right):
        u, v = wires[idx:idx+2]
        w, a, b = fresh(), fresh(), fresh()
        dots[u] = (t + 2*left) % 3
        dots[v] = 2*right % 3
        dots[w] = 2*(left + right) % 3
        stars.extend(((u, w, a), (v, b, w)))
        wires[idx:idx+2] = a, b

    for pos in range(k-1, 1, -1):
        x, y = fresh(), fresh()
        stars.append((wires[0], y, x))
        wires[:1] = x, y
        i, j = digits[:2] if pos == 2 else (0, 0)
        h = digits[pos]
        rung(1, 0, 0, 0)
        rung(0, 1, 2, 0)
        rung(1, 1, 2, 2+h)
        rung(0, 0, 2+i, 2+j)
    result = Diagram(stars, tuple(wires), tuple(dots))
    result.audit()
    return result


def seal(left, right, marks):
    """Join matching port indices with no permutation, reflecting the right disc."""
    left.audit()
    right.audit()
    k = len(marks)
    require(k == len(left.ports) == len(right.ports), 'different seam widths')
    dots = list(marks)
    stars = []
    for side, flip in ((left, False), (right, True)):
        rename = {e: j for j, e in enumerate(side.ports)}
        for e, value in enumerate(side.dots):
            if e not in rename:
                rename[e] = len(dots)
                dots.append(value)
        for row in side.stars:
            stars.append(tuple(rename[e] for e in (row[::-1] if flip else row)))
    result = Diagram(stars, (), tuple(dots))
    result.audit()
    return result


def sphere(g):
    """Check the supplied rotations, Euler characteristic and every edge's two sides."""
    g.audit()
    require(not g.ports and g.stars, 'need a closed, nonempty graph')
    darts = defaultdict(list)
    for i, row in enumerate(g.stars):
        for j, e in enumerate(row):
            darts[e].append(3*i+j)
    adj = [[] for _ in g.stars]
    succ = {}
    for p, q in darts.values():
        adj[p//3].append(q//3)
        adj[q//3].append(p//3)
        for start, end in ((p, q), (q, p)):
            succ[start] = end//3*3 + (end+1) % 3
    seen = {0}
    todo = [0]
    while todo:
        for v in adj[todo.pop()]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
    require(len(seen) == len(adj), 'components')
    incident = {}
    faces = 0
    for d in succ:
        if d not in incident:
            e = d
            while e not in incident:
                incident[e] = faces
                e = succ[e]
            require(d == e, 'broken face')
            faces += 1
    require(len(adj) - len(darts) + faces == 2, 'not a sphere')
    require(all(incident[p] != incident[q] for p, q in darts.values()), 'bridge')
    return dict(vertices=len(adj), edges=len(darts), faces=faces,
                simple=all(len(set(a)) == 3 for a in adj), connected=True,
                orientable_genus=0, bridges=0)


def evaluate(g):
    """Sweep one actual vertex at a time. No presumed solution or elimination order."""
    g.audit()
    live = ()
    table = {(): 1}
    peak = 1
    for row in g.stars:
        hit = set(live).intersection(row)
        remain = tuple(j for j, e in enumerate(live) if e not in hit)
        add = tuple(j for j, e in enumerate(row) if e not in hit)
        old = tuple((live.index(e), j) for j, e in enumerate(row) if e in hit)
        new = defaultdict(int)
        allowed = defaultdict(list)
        for choice in permutations(COLOURS):
            shared = tuple(choice[j] for _, j in old)
            appended = tuple(choice[j] for j in add)
            weight = times(*(power(choice[j], g.dots[row[j]]) for j in add))
            allowed[shared].append((appended, weight))
        for state, value in table.items():
            shared = tuple(state[i] for i, _ in old)
            retained = tuple(state[q] for q in remain)
            for extra, weight in allowed[shared]:
                new[retained + extra] ^= MUL[value][weight]
        live = tuple(live[q] for q in remain) + tuple(row[j] for j in add)
        table = {x: a for x, a in new.items() if a}
        peak = max(peak, len(table))
    require(set(live) == set(g.ports), 'dangling edges')
    order = tuple(live.index(i) for i in g.ports)
    return {tuple(x[j] for j in order): v for x, v in table.items()}, peak


def test_half(d):
    table, peak = evaluate(cap(d))
    for x in words(len(d)):
        target = mark(d, x) if not charge(x) else 0
        require(table.get(x, 0) == target, ('wrong boundary weight', x, target))
    return table, peak


def demo(k, direct=False):
    require(3 <= k <= 10, 'choose 3..10')
    a, b = (0,) * k, (1,) * k
    f, left_peak = test_half(a)
    g, right_peak = test_half(b)
    h = [MUL[f.get(x, 0)][g.get(x, 0)] for x in words(k)]
    cost, dots, answer = first(h, k)
    require(cost == 2*k-3 and dots == (0, 1)+(2,)*(k-2), 'unexpected cheapest reading')
    graph = seal(cap(a), cap(b), dots)
    out = dict(sphere(graph), ports=k, controls=sum(graph.dots)-cost, seam_dots=dots,
               seam_cost=cost, answer=answer, peak_by_half=[left_peak, right_peak])
    if direct:
        require(k <= 7, 'direct whole-graph checks limited to k<=7 in the demo')
        # Keep the cuts small by sweeping from the left wire towards the right wire.
        split = len(graph.stars)//2
        rev = Diagram(graph.stars[:split] + graph.stars[split:][::-1], (), graph.dots)
        raw, peak = evaluate(rev)
        require(raw == {(): answer}, 'closed evaluation')
        out['direct_peak'] = peak
    return graph, out


def main():
    p = argparse.ArgumentParser()
    p.add_argument('k', nargs='?', type=int, default=5)
    p.add_argument('--direct', action='store_true')
    p.add_argument('--graph', action='store_true')
    p.add_argument('--stars', action='store_true', help='just the vertex triples')
    args = p.parse_args()
    g, out = demo(args.k, args.direct)
    if args.graph:
        out.update(stars=g.stars, dots=g.dots, shared_edges=list(range(args.k)))
    print(json.dumps(g.stars if args.stars else out, indent=2))


if __name__ == '__main__':
    main()
