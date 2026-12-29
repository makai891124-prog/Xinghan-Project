"""Independent checks AFTER placement. No part of the general Lean proof uses them."""
from collections import Counter
import argparse
import json
from pathlib import Path

import check_moments as fraction
import foam
import moments
import spheres
import twig
from foam import check


def choices(rows, plan):
    """Count literal endpoint choices with the target exponents, over the integers."""
    g = twig.graph(rows)
    todo = {(u,v) for u in g for v in g[u] if u < v}
    need = [2-i for i in plan.dots]

    def solve(remaining, budget):
        while remaining:
            incident = [[] for _ in g]
            for e in sorted(remaining):
                for a in e:
                    incident[a].append(e)
            if any(not 0 <= q <= len(t) for q,t in zip(budget,incident)):
                return 0
            tight = next((v for v,t in enumerate(incident) if t and budget[v] in (0,len(t))), None)
            if tight is None:
                e = min(remaining)
                total = 0
                for a in e:
                    next_budget = budget[:]
                    next_budget[a] -= 1
                    total += solve(remaining - {e}, next_budget)
                return total
            to_self = budget[tight] > 0
            for e in incident[tight]:
                budget[tight if to_self else sum(e)-tight] -= 1
                remaining.remove(e)
        return int(not any(budget))
    return solve(todo,need)


def raw(net, cert, addresses):
    m = moments.movie(net, cert.steps)
    original = fraction.raw(fraction.section(m,m))
    check(fraction.cleared(original,addresses) == 1, 'original fractions')
    return len(original)


def record(p,net,c,addresses):
    return dict(stars=net, blocks=p.blocks, disk_order_dots=p.dots,
                steps=c.steps, film_dots=c.dots, edges=addresses,
                face_sizes=sorted(map(len,foam.faces(net))))


def counts(rows, p):
    twig.verify_plan(rows,p)
    z = choices(rows,p)
    check(z == 3**sum(bool(t) for _,t,_ in p.blocks), 'integer multiplicity')
    return z


def sample():
    ts = spheres.belts(5,2)
    p,net,c,edges = twig.cut_corners(ts)
    sample = record(p,net,c,edges)
    sample['choices'] = counts(twig.rotation(spheres.dual(ts)),p)
    sample['cell_states'] = raw(net,c,edges)
    check(sample['cell_states'] == 7200, 'football compatible states')
    check(Counter(sample['face_sizes']) == {5:12,6:20}, 'football')
    check(sorted(edges) == [38,43,50,53,55,58,58,60,62,78], 'locations')
    return sample


def limits():
    h = twig.rotation(foam.TETRA)
    net, bad, _ = twig.movie_for(h)
    try:
        twig.place(h)
    except ValueError as exc:
        check(str(exc)=='K4 component','wrong rejection')
    else:
        raise AssertionError('accepted K4')
    fixed = moments.movie(net,bad)
    check(not fraction.raw(fraction.section(fixed,fixed)),'four distinct nonzero colors')
    check(not foam.truncated(foam.forms(bad)[1]),'K4 polynomial')
    alt, _ = foam.find(net,100)
    info = foam.verify(net,alt)
    loc = [e for e,d in zip(info['disks'],alt.dots) for _ in range(d)]
    new = raw(net,alt,loc)
    octa = tuple(tuple(j for j in range(6) if i//2!=j//2) for i in range(6))
    check(all(i//2 != j//2 for i,row in enumerate(octa) for j in row),'octa coloring')
    f = [(1<<i)|(1<<j) for i,row in enumerate(octa) for j in row if i<j]
    check(not foam.truncated(f), 'octahedron moment failure')
    return dict(stars=net, zero_steps=bad, other_steps=alt.steps, other_dots=alt.dots,
                other_edges=loc, other_states=new, octahedron=octa)


def tests():
    diamond = ((1,6,7),(0,2,3),(1,3,5),(1,2,5),(5,6,7),(2,3,4),(0,4,7),(0,4,6))
    check(twig.place(diamond).blocks[0][0]=='shared','missing shared branch')
    groups = Counter()
    def run(r):
        p = twig.place(r)
        groups.update(reason for reason,_,_ in p.blocks)
        return counts(r,p)
    cubes = twig.rotation(spheres.dual(spheres.belts(4,1)))
    both = diamond + tuple(tuple(a+8 for a in r) for r in cubes)
    check(run(()) == run(((),)) == 1 and run(diamond) == 3 and run(both)==9, 'components')
    for rows in [((1,),(0,)), ((1,2,3),(0,),(0,),(0,)),((1,2),(0,2),(0,1))]:
        check(run(rows)==1,'forest or cycle')
        p,net,c,a = twig.build(rows)
        foam.verify(net,c)
        raw(net,c,a)
    for i in range(80):
        ts = spheres.flipped(spheres.belts(4+i%5,1+i%2),8+i%9,11*i+1)
        rows = twig.rotation(spheres.relabel(spheres.dual(ts),i*17))
        check(run(rows) == 3, 'three choices')
        p,net,c,a = twig.build(rows)
        if len(rows) <= 10:
            foam.verify(net,c)
            raw(net,c,a)
    check(set(groups)=={'low','shared','all-in','apart','prefix'}, 'missing example')
    large = []
    ts = spheres.belts(5,2)
    for _ in range(2):
        ts = spheres.subdivide(ts)
        p,net,c,a = twig.cut_corners(ts)
        check(len(a)*6 == len(net), 'area budget')
        large.append((len(ts),len(net),len(a)))
    return dict(cases=groups,cut_corners=large)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write', action='store_true')
    args = ap.parse_args()
    result = dict(football=sample(), limits=limits(), tests=tests())
    path = Path(__file__).parent/'checks'/'twig.json'
    content = (json.dumps(result,separators=(',',':'),sort_keys=True)+'\n').encode()
    if args.write:
        path.write_bytes(content)
    check(content == path.read_bytes(), 'record drift')
    print('PASS twig, 7200 compatible states, 3 choices',result['tests'])


if __name__ == '__main__':
    main()
