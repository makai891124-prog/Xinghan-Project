"""Independent small exact checks. These experiments are not the general proof."""
from __future__ import annotations
import argparse
from collections import Counter
from itertools import permutations, product
from pathlib import Path
from random import Random
import json
import sys

from operators import test as test_operators
from pulses import test as test_pulses
from spins import test as test_spins
from transport import check as check_translations
from currents import blind, clean, count_layouts, incidences, tetrahedron, twisted
from seam import (COLOURS, INV, MUL, charge, digits, first, interpolate, keep, layer_counts,
                  mark, power, require, restore, retained, size, times, transform, words)
from strips import Diagram, cap, demo, evaluate, seal, sphere, test_half
from polygon import circle, demo as polygon_demo, pentagon, starts, witness

HERE = Path(__file__).resolve().parent


def gf4(a, b):
    """Independent polynomial multiply over F2, modulo z^2 + z + 1."""
    t = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
    return t ^ (7 if t & 4 else 0)


def naive(values, n, d):
    out = 0
    for x, a in zip(words(n), values, strict=True):
        for i, e in enumerate(d):
            for _ in range(e):
                a = gf4(a, x[i])
        out ^= a
    return out


def rank(rows):
    pivots = {}
    for row in rows:
        v = list(row)
        for i, r in pivots.items():
            if v[i]:
                v = [a ^ gf4(v[i], b) for a, b in zip(v, r)]
        if any(v):
            k = next(i for i, a in enumerate(v) if a)
            pivots[k] = [gf4(a, INV[v[k]]) for a in v]
    return len(pivots)


def algebra(large):
    rng = Random(170887)
    require(all(gf4(a,b) == MUL[a][b] for a in range(4) for b in range(4)), 'field table')
    levels = []
    for n in range(11 if large else 9):
        seq = [d for d in digits(n) if keep(d)]
        counts = Counter(map(sum, seq))
        require(len(seq) == size(n), 'dimension')
        require([counts[i] for i in range(2*n+1)] == layer_counts(n), 'layer recurrence')
        if n >= 3:
            require(max(counts) == 2*n-3 and counts[2*n-3] == 1, 'summit')
        for _ in range(3):
            y = [rng.randrange(4) for _ in seq]
            f = restore(y, n)
            require(retained(f,n) == y, 'restore arbitrary readings')
            u = [rng.randrange(4) if not charge(x) else 0 for x in words(n)]
            v = transform(u,n)
            require(transform(v,n,True) == u, 'inverse')
            require(restore(retained(u,n),n) == u, 'restore arbitrary profiles')
            co = interpolate(u, n)
            require(all(not a or keep(d) for a,d in zip(co,digits(n))), 'interpolation support')
            require(all(a == b for a,b,x in zip(u,transform(co,n),words(n)) if not charge(x)),
                    'interpolation values')
            nonzero = [(sum(d),d,a) for d,a in zip(digits(n),v) if a]
            best = first(u,n)
            require((not nonzero and best is None) or (nonzero and min(nonzero)[0] == best[0]),
                    'ordered by cost')
            for r in range(3):
                prices = [c for c,_,_ in nonzero if c%3 == r]
                short = [c for c,d,_ in nonzero if c%3 == r and keep(d)]
                require(min(prices, default=None) == min(short, default=None), 'residue')
            if n <= (5 if large else 4):
                require(all(naive(u,n,d) == a for d,a in zip(digits(n),v)), 'direct moments')
        if n <= (6 if large else 5):
            valid = [x for x in words(n) if not charge(x)]
            rows = [[mark(d,x) for x in valid] for d in seq]
            require(rank(rows) == len(seq), 'ordinary elimination')
            data = [(d, [mark(d,x) for x in valid]) for d in digits(n)]
            for cost in range(2*n+1):
                a = sum(1 for d in seq if sum(d) <= cost and (cost-sum(d))%3 == 0)
                require(rank(row for d,row in data if sum(d)<=cost and (cost-sum(d))%3==0) == a,
                        'filtered rank')
        levels.append(len(seq))
    return levels


def orientation_reference(g,d):
    """Brute force local permutations only for tiny graphs, for comparison."""
    line = incidences(g)
    layout = Counter()
    for z in product(permutations((-1,0,1)),repeat=len(g.stars)):
        if any(z[line[e][0][0]][line[e][0][1]] != 1-a for e,a in zip(g.ports,d)):
            continue
        if all((g.dots[e]+sum(z[v][i] for v,i in q))%3 == 0 for e,q in line.items() if len(q)==2):
            layout[tuple(row.index(0) for row in z)] += 1
    return Counter(layout.values())


def cycle_and_tets(large):
    rng = Random(18694)
    tested = brute = 0
    for n in range(3, 8 if large else 6):
        for j in range(6 if large else 3):
            g = circle(n)
            g.dots = tuple([rng.randrange(3) for _ in range(n)]+[0]*n)
            for d,a in zip(digits(n),twisted(g)):
                obs = count_layouts(g,d,all_cuts=n<=4)
                require(a == obs['parity'], 'ring and orientation agree')
                if n==3:
                    require(obs['by_multiplicity']==orientation_reference(g,d), 'direct half slots')
                    brute += 1
                tested += 1
    for idx,d in enumerate(digits(6)):
        g = tetrahedron(d)
        obs = count_layouts(g,(),all_cuts=True)
        norm = clean(g)
        reduced = count_layouts(norm,())
        require(reduced['ambiguous']==0, 'clean representative')
        require(obs['parity']==twisted(g)[0]==reduced['parity']==twisted(norm)[0],
                'gauge and direct calculation')
        if large or idx%47==0:
            require(obs['by_multiplicity']==orientation_reference(g,()), 'orientation multiplicity')
            brute += 1
        tested += 1
    require(count_layouts(tetrahedron((1,)*6),())['rigid']==6, 'even number of rigid layouts')
    require(count_layouts(tetrahedron(),())['ambiguous']==3, 'free cycles')
    return dict(tests=tested, raw_permutation_tests=brute, k4=blind(tetrahedron()))


def controls(large):
    rng = Random(933779)
    checks = 0
    for n in range(3,10 if large else 8):
        seq = digits(n) if n <= (5 if large else 4) else [tuple(rng.randrange(3) for _ in range(n))
                                                         for _ in range(4)]
        base = cap((0,)*n)
        for d in seq:
            graph = cap(d)
            require(base.stars==graph.stars and base.ports==graph.ports, 'same graph')
            test_half(d)
            checks += 1
    for x in words(5):
        require(pentagon(x) == int(bool(starts(x))), 'pentagon gate')
    out = [demo(k,k<=7)[1] for k in range(3,11 if large else 9)]
    rims = [polygon_demo(k) for k in range(3,11 if large else 9)]
    for q,r in zip(out,rims):
        n = q['ports']
        require((q['vertices'],q['edges'],q['faces']) ==
                (18*(n-2),27*(n-2),9*(n-2)+2), 'sphere size')
        require(q['simple'] and r['simple'] and r['vertices']==10*n-18, 'graph structure')
        require(q['seam_cost']==2*n-3 and q['answer']==1, 'sharp pair')
        require(r['reading']==1 and sum(r['seam'])==n, 'sharp face')
    return dict(assigned_programs=checks, pairs=out, polygons=rims)


def bad_gluing():
    a = {x for x in words(5) if starts(x)}
    b = {x for x in words(5) if starts(tuple(x[(2*i)%5] for i in range(5)))}
    require(len(a)==len(b)==30 and not a & b, 'different socket orders')
    require(a | b == {x for x in words(5) if not charge(x)}, 'conjugate masks')
    require(len(a & a)==30, 'parallel')
    g = seal(circle(5),circle(5),(0,)*5)
    sphere(g)
    # A deliberate orientation error must be rejected.
    broken = Diagram([g.stars[0][::-1],*g.stars[1:]],(),g.dots)
    try:
        sphere(broken)
    except ValueError:
        pass
    else:
        raise ValueError('missing orientation check')
    # k5 moment is tested on the real closed 32-vertex graph.
    g1 = seal(circle(5),cap([2]*5),witness(5))
    goal = evaluate(g1)[0]
    require(goal=={():1}, 'marked pentagon')
    bad = Diagram(g1.stars,(),(1,1)+g1.dots[2:])
    require(evaluate(bad)[0]=={}, 'a total of five is insufficient without the right positions')
    return dict(parallel=len(a), star=len(b), intersection=len(a & b), balanced=len(a|b))


def xinghan_probe(large):
    candidates = [HERE.parents[2]/'four-color'/'marked', HERE.parents[2]/'marked', HERE.parent/'marked']
    loc = next((q for q in candidates if (q/'needle.py').is_file()),None)
    require(loc is not None, 'expected sibling four-color/marked/needle.py')
    sys.path.insert(0,str(loc))
    try:
        from needle import evaluate as old
        cnt = 0
        for k in range(3, 9 if large else 7):
            for g in (seal(cap((0,)*k), cap((1,)*k),(0,1)+(2,)*(k-2)),
                      seal(circle(k),cap((2,)*k),witness(k))):
                pos = len(g.stars)-9*(k-2)
                stars = g.stars[:pos]+g.stars[pos:][::-1]
                require(old(stars,g.dots)==1, 'prior contraction on summit')
                require(old(stars,(0,)*k+g.dots[k:])==0, 'prior contraction without seam dots')
                cnt += 2
        return cnt
    finally:
        sys.path.pop(0)


def run(large=False, prior=False):
    return dict(large=large, levels=algebra(large), shapes=controls(large),
                orientation=cycle_and_tets(large), masks=bad_gluing(),
                translations=check_translations(large), operators=test_operators(large),
                pulses=test_pulses(large), spins=test_spins(large,prior),
                legacy_checks=xinghan_probe(large) if prior else 0)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--full',action='store_true')
    p.add_argument('--legacy',action='store_true')
    p.add_argument('--json',action='store_true')
    p.add_argument('--replay',action='store_true',help='compare the full result with the shipped JSON')
    args = p.parse_args()
    data = run(args.full or args.replay,args.legacy or args.replay)
    if args.replay:
        actual = json.loads(json.dumps(data))
        expected = json.loads((HERE/'results.json').read_text('utf8'))
        require(actual==expected, 'results.json mismatch')
    if args.json:
        print(json.dumps(data, indent=2))
    else:
        print('OK',data['levels'],data['shapes']['assigned_programs'],'programs',
              data['orientation']['tests'],'layout comparisons',data['legacy_checks'],'legacy checks')


if __name__=='__main__':
    main()
