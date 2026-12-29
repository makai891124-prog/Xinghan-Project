"""Choose a minimum set of linear turn observations on a connected cubic graph.

Input is only an ordered list of triples. The constructor never asks for a
coloring. The separate function interpret() lets a reader test a sign choice.
No claim of efficient general search or unrestricted four-color proof is made.
"""
from __future__ import annotations

import argparse
from itertools import product
import json
from pathlib import Path

import examples
from probe import Return

SAMPLES = ('theta', 'tetrahedron', 'triangle_prism', 'cube', 'pentagon_prism',
           'K33_nonplanar', 'Petersen_nonplanar', 'bridge', 'loops', 'dodecahedron')


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def endpoints(g):
    """Check connectedness. Equal triples at different indices remain distinct."""
    require(g.stars and not g.circles, 'need a nonempty graph with no loose circles')
    pairs = [[] for _ in range(g.n)]
    for v, star in enumerate(g.stars):
        for e in star:
            pairs[e].append(v)
    seen, todo = {0}, [0]
    while todo:
        for e in g.stars[todo.pop()]:
            for v in pairs[e]:
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
    require(len(seen) == len(g.stars), 'expected one connected component')
    return pairs


def columns(g):
    """Same reverse total pass and forward turn pass as Lean. Names keep last."""
    seq = [a for star in g.stars for a in star]
    names = list(dict.fromkeys(reversed(seq)))[::-1]
    pool = [[int(e == a) for a in range(g.n)] for e in names]
    used, knobs = [], []
    for total, order in ((True, reversed(range(len(g.stars)))),
                         (False, range(len(g.stars)))):
        for i in order:
            a, b, c = g.stars[i]
            vals = [(w[a] + w[b] + w[c] if total else w[a] - w[b]) % 3
                    for w in pool]
            j = next((j for j, v in enumerate(vals) if v), None)
            if j is None:
                continue
            y = [(v * vals[j]) % 3 for v in pool[j]]
            if not total:
                for h, z in enumerate(knobs):
                    t = z[a] - z[b]
                    knobs[h] = [(x - t * r) % 3 for x, r in zip(z, y)]
                used.append(i)
                knobs.append(y)
            pool = [[(x - v * r) % 3 for x, r in zip(w, y)]
                    for w, v in zip(pool, vals)]
    return used[::-1], knobs[::-1]


def experiment(g, selected):
    """Pairs are (vertex, power). Add one extra pair if the charge needs it."""
    power = -len(selected) % 3
    return ([(selected[0], power)] if power else []) + [(i, 1) for i in selected]


def place(g, plan, word):
    d = [0] * g.n
    for (i, k), b in zip(plan, word, strict=True):
        e = g.stars[i][b]
        d[e] = (d[e] + k) % 3
    return d


def draw(g):
    """Only graph data and parity projections enter the search, never interpret()."""
    pairs = endpoints(g)
    selected, knobs = columns(g)
    require(selected == g.basis.items[::-1], 'elimination mismatch')
    plan = experiment(g, selected)
    # A failed depth-first search in Lean returns the all-right leaf.
    for index, word in enumerate(product(range(2), repeat=len(plan)), 1):
        d = place(g, plan, word)
        light = g.read(d)
        if light:
            break
    n, k = len(g.stars), len(selected)
    require(2*k in (n, n-2), 'dimension')
    require(2*k != n or light, 'two-bank case went dark')
    return dict(stars=g.stars, pairs=pairs, n=n, k=k, selected=selected, knobs=knobs,
                plan=plan, cost=sum(v for _, v in plan), word=word, leaf=index,
                dots=d, spent=sum(d), light=light, candidates=2**len(plan),
                support=len(g.support()))


def interpret(rec, signs):
    """Post-hoc view only. Pass one independent ± sign for each selected turn."""
    require(len(signs) == rec['k'] and all(z in (-1, 1) for z in signs), 'signs')
    x = [sum(j * v for j, v in zip(signs, col)) % 3
         for col in zip(*rec['knobs'])] if signs else [0] * len(rec['pairs'])
    turns = [(x[a] - x[b]) % 3 for a, b, _ in rec['stars']]
    return x, [v for v, h in enumerate(turns) if not h]


def strip(g):
    """Lamp values only, in binary order. No valid assignment is stored."""
    r = draw(g)
    r['lights'] = ''.join(str(g.read(place(g, r['plan'], w)))
                          for w in product(range(2), repeat=len(r['plan'])))
    return r


def samples():
    data = examples.cases()
    return {name: draw(data[name]) for name in SAMPLES}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group()
    g.add_argument('--sample', choices=SAMPLES)
    g.add_argument('--graph', type=Path, help='UTF-8 JSON list of integer triples')
    p.add_argument('--json', action='store_true')
    args = p.parse_args()
    if args.graph:
        data = {args.graph.name: draw(Return(json.loads(args.graph.read_text('utf8'))))}
    elif args.sample:
        data = {args.sample: draw(examples.cases()[args.sample])}
    else:
        data = samples()
    if args.json:
        print(json.dumps(data, ensure_ascii=False, indent=2))
    else:
        print('graph                 n   k   tested / leaves   dots / budget   Z')
        for key, r in data.items():
            print(f"{key:21s}{r['n']:2d}  {r['k']:2d}   {r['leaf']:5d} / {r['candidates']:<6d}"
                  f"     {r['spent']:2d} / {r['cost']:<2d}     {r['light']}")


if __name__ == '__main__':
    main()
