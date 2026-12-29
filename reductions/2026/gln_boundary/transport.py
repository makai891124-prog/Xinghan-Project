"""Move a whole family of seam readings without finding a colouring.

The seam graph is bipartite regardless of planarity. Vertex rotations
erase tree-edge exponents and leave alternating sums on the chords.
Coordinates 0,1,2 in this file are exponents modulo three.
"""
from __future__ import annotations

from itertools import product
from random import Random
import argparse
import json
from seam import digits, mark, require, times
from strips import Diagram, cap, evaluate, seal, sphere
from polygon import circle, witness


def owners(side):
    side.audit()
    ends = [[] for _ in side.dots]
    for v, row in enumerate(side.stars):
        for edge in row:
            ends[edge].append(v)
    return ends


def potentials(left, right, d):
    """Breadth-first deterministic spanning forest on the actual seam."""
    require(len(left.ports) == len(right.ports) == len(d), 'seam width')
    require(all(x in range(3) for x in d), 'digits')
    a, b = owners(left), owners(right)
    n = len(left.stars)
    joins = [(a[i][0], n+b[j][0]) for i, j in zip(left.ports, right.ports)]
    adj = [[] for _ in range(n+len(right.stars))]
    for j, (v, w) in enumerate(joins):
        adj[v].append((w, j))
        adj[w].append((v, j))
    labels, tree = {}, set()
    for v, neighbours in enumerate(adj):
        if not neighbours or v in labels:
            continue
        labels[v] = 0
        queue = [v]
        for u in queue:
            for w, j in adj[u]:
                if w not in labels:
                    tree.add(j)
                    labels[w] = (-d[j]-labels[u]) % 3
                    queue.append(w)
    rest = tuple((dot+labels[v]+labels[w]) % 3 for dot, (v, w) in zip(d, joins))
    require(not any(rest[j] for j in tree), 'tree not cleared')
    forest = tuple(sorted(tree))
    chords = tuple(j for j in range(len(d)) if j not in tree)
    return (tuple(labels.get(i,0) for i in range(n)),
            tuple(labels.get(n+i,0) for i in range(len(right.stars))), rest, forest, chords)


def move(side, labels):
    """Cyclically shift every local triple, keeping a bare open boundary."""
    ends = owners(side)
    require(len(labels) == len(side.stars), 'wrong number of vertices')
    shift = tuple(labels[ends[e][0]] for e in side.ports)
    dots = tuple(0 if len(q) == 1 else (a + sum(labels[i] for i in q)) % 3
                 for q, a in zip(ends, side.dots))
    return Diagram(side.stars, side.ports, dots), shift


def contract(left, right, d):
    f, _ = evaluate(left)
    h, _ = evaluate(right)
    ans = 0
    for x in f.keys() & h.keys():
        ans ^= times(f[x], h[x], mark(d,x))
    return ans


def verify(left, right, d):
    l, r, out, forest, chords = potentials(left, right, d)
    x, a = move(left, l)
    y, b = move(right, r)
    require(tuple((i+j+k) % 3 for i,j,k in zip(d,a,b)) == out, 'wrong seam')
    for old,new,shift in [(left,x,a), (right,y,b)]:
        f, _ = evaluate(old)
        g, _ = evaluate(new)
        require(f == {t: times(mark(shift,t),v) for t,v in g.items()}, 'individual table')
    before, after = contract(left,right,d), contract(x,y,out)
    require(before == after, 'changed scalar')
    g, alt = seal(left,right,d), seal(x,y,out)
    require(g.stars == alt.stars, 'changed graph')
    return dict(before=before, after=after, d=d, cleared=out,
                former_internal=sum(g.dots)-sum(d), new_internal=sum(alt.dots)-sum(out),
                forest=forest, chords=chords)


def demo(k=5):
    require(3 <= k <= 10, 'choose 3 through 10')
    a, b = cap([0]*k), cap([1]*k)
    c, e = circle(k), cap([2]*k)
    output = {}
    for name,l,r,d in [('strip',a,b,(0,1)+(2,)*(k-2)),('face',c,e,witness(k))]:
        rec = verify(l,r,d)
        require(rec['after']==1 and not any(rec['cleared']), 'a forest suffices')
        rec['vertices'] = sphere(seal(l,r,d))['vertices']
        output[name] = rec
    return output


def opposite_edges(a=0):
    """Two disjoint port pairs on one internal edge of a tetrahedron."""
    return Diagram([(0,1,4),(2,3,4)],(0,1,2,3),(0,0,0,0,a))


def cross_edges(b=0):
    return Diagram([(0,4,3),(1,2,4)],(0,1,2,3),(0,0,0,0,b))


def parallel_edges(b=0):
    return Diagram([(1,4,0),(3,4,2)],(0,1,2,3),(0,0,0,0,b))


def subtables(left, right):
    # For each d decide whether ANY pair of internal controls gives nonzero.
    # Only the small two-pair examples have one internal digit per side.
    hist = {}
    for d in digits(4):
        any_ok = False
        for a,b in product(range(3),repeat=2):
            rec = verify(left(a),right(b),d)
            any_ok |= bool(rec['after'])
        ch = tuple(rec['cleared'][i] for i in rec['chords'])
        if ch in hist:
            require(hist[ch]==any_ok,'forest-equivalent families must agree')
        hist[ch] = any_ok
    return [''.join(map(str,t)) for t in sorted(hist) if hist[t]]


def check(large=False):
    examples = [demo(k) for k in range(3,9 if large else 6)]
    one = subtables(opposite_edges,cross_edges)
    two = subtables(opposite_edges,parallel_edges)
    require(one==['1','2'], 'one point is necessary on the square')
    require(two==['11','12','21','22'], 'one necessary point on each parallel cycle')
    # Check the two examples against actual sphere rotation systems.
    nets = []
    for r in (cross_edges,parallel_edges):
        g = seal(opposite_edges(),r(),(0,)*4)
        nets.append(sphere(g))
    rng = Random(716)
    same_moves = 0
    for k in range(3,7 if large else 5):
        d = tuple(rng.randrange(3) for _ in range(k))
        L,R = cap((0,)*k),circle(k)
        base = potentials(L,R,d)
        for _ in range(12 if large else 3):
            def randomize(side):
                return Diagram(side.stars,side.ports,
                    tuple(0 if i in side.ports else rng.randrange(3) for i in range(len(side.dots))))
            l,r = randomize(L),randomize(R)
            require(base == potentials(l,r,d), 'the moves must ignore internal dots')
            verify(l,r,d)
            same_moves += 1
    return dict(examples=examples,one_cycle=one,two_cycles=two,nets=nets,translations=same_moves)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('k',type=int,nargs='?',default=5)
    p.add_argument('--test',action='store_true')
    opt = p.parse_args()
    print(json.dumps(check(True) if opt.test else demo(opt.k),indent=2))
