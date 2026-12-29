"""The same closed 26-vertex plane web at every tick. Only two exponents move."""
from __future__ import annotations
import json

from operators import Interface, eliminate, times as mm
from polygon import circle
from seam import COLOURS, charge, digits, first, power, require, times, transform, words
from strips import Diagram, evaluate, seal, sphere
from collections import Counter
from itertools import permutations

def counts(g):
    """Keep exact natural counts, ignoring all dot labels."""
    g.audit()
    paths = {(): 1}
    live = ()
    for triple in g.stars:
        pending = tuple(e for e in live if e not in triple) + tuple(e for e in triple if e not in live)
        out = Counter()
        for key, value in paths.items():
            seen = dict(zip(live,key,strict=True))
            for q in permutations(COLOURS):
                if all(seen.get(i,t)==t for i,t in zip(triple,q,strict=True)):
                    now = seen | dict(zip(triple,q,strict=True))
                    out[tuple(now[e] for e in pending)] += value
        paths,live = out,pending
    return {tuple(x[live.index(e)] for e in g.ports): t for x,t in paths.items()}


def panel(pulse=0, mirror=False):
    """Pulse the second spoke of the 5-gon. Four unmarked rungs follow."""
    base = circle(5)
    ports, stars, dots = list(base.ports), list(base.stars), list(base.dots)
    dots[ports[1]] = pulse
    for i in range(4):
        u,v = ports[i:i+2]
        w = len(dots)
        dots.extend((0,0,0))
        stars.extend(((u,w,w+1),(v,w+2,w)))
        ports[i:i+2] = w+1,w+2
    if mirror:
        # Conjugate both the boundary walk and the vertex rotations.
        ports = [ports[(1-i)%5] for i in range(5)]
        stars = [row[::-1] for row in stars]
    g = Diagram(stars,tuple(ports),tuple(dots))
    g.audit()
    return g


def pulse_value(x, pulse):
    a,b,c,d,e = x
    if charge(x):
        return 0
    v = lambda i: power(i,pulse)
    return (v(a) if b==c else 0) ^ ((v(d)^v(e)) if (a==e)^(b==e) else 0)


def web(a=0,b=0,marks=(0,)*5):
    return seal(panel(a),panel(b,True),marks)


def ordered(z):
    """Reverse the order of visiting vertices on the right, preserving every rotation."""
    return Diagram(z.stars[:13]+z.stars[13:][::-1],(),z.dots)


def echo(m,n,r):
    return int(m==0 and (n+r)%3==0) ^ int(n==0 and (m+r)%3==0)


def scan_orders(h, lo, ro):
    """Multiply first at each time, union the resulting operators afterwards."""
    result = {}
    for delay in range(10):
        records = [h[(int(t>=5),int((t+delay)%10>=5))] for t in range(10)]
        compatible = sum(t//5 != (t+delay)%10//5 for t in range(10))
        result[delay] = dict(lit_times=compatible, rank=eliminate(lo.scan(records)))
        require(result[delay]['rank'] == (0 if not delay else 12), 'phase support')
    wrong = eliminate(mm(lo.scan(ro[0]),lo.scan(ro[1])))
    require(wrong==12, 'marginal union control')
    return dict(separate_times=wrong, clocks=result)


def test(large=False):
    original = web()
    facts = sphere(original)
    require(facts==dict(vertices=26,edges=39,faces=15,simple=True,connected=True,
                        orientable_genus=0,bridges=0),'wrong embedded web')
    counts0,counts1 = [counts(panel(mirror=h)) for h in [False,True]]
    integer_common = counts0.keys() & counts1.keys()
    z0 = sum(counts0[x]*counts1[x] for x in integer_common)
    require(counts(ordered(original))=={():z0} and z0==144, 'unmarked integer total')
    q = Interface(5)
    f = [evaluate(panel(i))[0] for i in range(3)]
    g = [evaluate(panel(i,True))[0] for i in range(3)]
    for i in range(3):
        for x in words(5):
            a,b,c,d,e = x
            require(pulse_value(x,i)==f[i].get(x,0) and
                    pulse_value((b,a,e,d,c),i)==g[i].get(x,0),'pulse identity')
    left = [q.read(lambda x: z.get(x,0)) for z in f]
    right = [q.read(lambda x: z.get(x,0)) for z in g]
    layers,records = {},{}
    shots = 0
    for m,n in digits(2):
        common = f[m].keys() & g[n].keys()
        h = {x:times(f[m][x],g[n][x]) for x in common}
        record = q.read(lambda x: h.get(x,0))
        records[m,n] = record
        ij = mm(q.action(left[m]),q.action(right[n]))
        require(ij==q.action(record) and eliminate(ij)==len(h), 'Hankel compatibility')
        values = [h.get(x,0) for x in words(5)]
        mnts = dict(zip(digits(5),transform(values,5),strict=True))
        weights = Counter(sum(d) for d,t in mnts.items() if t)
        k = m or n
        hit = (m==0)^(n==0)
        require(len(h)==(6 if hit else 0) and sum(weights.values())==(54 if hit else 0),
                'wrong moment support')
        require(all(mnts[0,0,0,0,r]==echo(m,n,r) for r in range(3)),'one-port identity')
        best = first(values,5)
        require(best==((3-k,(0,0,0,0,3-k),1) if hit else None), 'minimal cost')
        for d,val in mnts.items():
            if not large and any(d[:4]):
                continue
            z = web(m,n,d)
            require(z.stars==original.stars and z.dots[11]==m and z.dots[28]==n and
                    sum(z.dots[5:])==m+n and z.dots[:5]==d,'topology or dot changed')
            require(evaluate(ordered(z))[0].get((),0)==val,'raw vertex contraction')
            shots += 1
        layers[f'{m}{n}'] = dict(common=len(h), lit=sum(weights.values()), degrees=dict(weights),
                                  first=best)
    schedule = scan_orders(records,q,[left[:2],right[:2]])
    return dict(web=facts, labelled_colourings=z0, unweighted_common=len(integer_common),
                positive_counts=[len(counts0),len(counts1)],
                weighted=[list(map(len,f)),list(map(len,g))],
                layers=layers, clocks=schedule, vertex_checks=shots)


if __name__ == '__main__':
    print(json.dumps(test(True),indent=2))
