"""One web, two movies. Reconstruct the inherited order, not only the graph.

The raw foam computation enumerates facet colorings strictly AFTER the
algebra has produced the predictions. It is not used by exchange.response.
"""
from ast import literal_eval
from collections import Counter
from itertools import combinations,product
from pathlib import Path
from random import Random
import argparse
import json

import check_moments as frac
import exchange
import foam
import pivot
import wide
from foam import check, faces, forms, indices
from guard import bridges
from moments import movie

HERE = Path(__file__).resolve().parent
WEB = (
    (0,6,13),(1,7,15),(18,8,16),(3,9,17),(4,10,12),(5,11,14),
    (0,12,8),(4,13,11),(1,14,9),(5,15,10),(2,16,7),(21,17,6),
    (20,22,18),(20,2,19),(23,21,22),(23,19,3))
PORTS = (13,14,16,17)
ORDERS = ((23,20,12,0,2,15,1,3),(23,20,0,4,5,1,2,3))
PAIRS = ((2,3),(0,2),(0,3),(1,2),(1,3),(0,1))


def from_lean(name):
    # Only literal lists of small integers or triples.
    src = (HERE.parent/'Lean/FifteenExchangeWeb.lean').read_text('utf8')
    body = src.split('def '+name+' : ',1)[1].split(':= ',1)[1]
    return literal_eval(body.split('\ndef ',1)[0].strip())


def geometry():
    check(faces(WEB) and Counter(map(len,faces(WEB)))=={4:6,6:4},'rotation')
    nodes = set(range(16))
    ends = [tuple(i for i,t in enumerate(WEB) if e in t) for e in range(24)]
    check(all(len(e)==2 for e in ends) and len(set(ends))==24,'simplicity')
    check(not bridges(WEB),'bridge')
    seen = 0
    for k in range(3):
        for gone in combinations(range(16),k):
            keep = nodes.difference(gone)
            colors = {min(keep):0}
            stack = list(colors)
            while stack:
                i = stack.pop()
                for e in WEB[i]:
                    a,b = ends[e]
                    j = b if i==a else a
                    if j in keep:
                        if j not in colors:
                            colors[j] = 1-colors[i]
                            stack.append(j)
                        check(colors[i]!=colors[j],'bipartition')
            check(set(colors)==keep,'separator')
            seen += 1
    check(seen==137,'missing deletion test')
    check(tuple(from_lean('web'))==WEB and tuple(from_lean('ports'))==PORTS,'Lean web')
    check(from_lean('zero')==[6,5,4] and from_lean('panel')==[0,1,2,3],'Lean partition')
    return ends


def film(order):
    g = WEB
    z = []
    for e in order:
        [(m,g)] = [(m,t) for m,t in foam.reductions(g) if m[:2]==('zip',e)]
        z.append(m)
    check(not g,'non-empty remainder')
    return tuple(z)


def cells(table):
    return [table[i]>>j&1 for i,j in PAIRS]


def example(side):
    path = film(ORDERS[side])
    seeds,raw,tags = forms(path)
    check(len(seeds)==7 and all(tags[e].bit_count()==1 for e in PORTS),'four visible ports')
    perm = [tags[e].bit_length()-1 for e in PORTS]
    check(len(set(perm))==4,'port collision')
    perm += sorted(set(range(7)).difference(perm))
    def change(mask):
        return sorted(perm.index(i) for i in indices(mask))
    grid = [change(a) for a in raw]
    check(grid==from_lean(('left','right')[side]),'Lean factors')
    check([change(tags[e]) for e in range(24)]==from_lean(('tagsL','tagsR')[side]),'Lean labels')
    r = tuple(sum(1<<x for x in row) for row in grid)
    res = exchange.response(7,r,(6,5,4))
    table = res['table']
    layers = exchange.shortest(table,(2,3,0,1,4,5,6))
    check(layers==((11,7),(2,1))[:1+side],'CD-first decomposition')
    check(len(layers)==len(res['layers']) and pivot.rank(table)==2*len(layers),'length')
    check(exchange.join(layers,7)==table,'reconstruction')
    guess = exchange.predict(table,2,3)
    bits = cells(table)
    check(cells(guess)==[1]*5+[0] and bits==[1]*5+[side],'five readings')
    check(wide.peel(7,r,(6,5,4))['status']==('one','outside')[side],'prior rule')

    # Exact integer choices, retaining multiplicity, before taking parity.
    count = Counter(tuple(v.count(i) for i in range(7)) for v in product(*grid))
    totals = [count[tuple(int(h in pair) for h in range(4))+(2,2,2)] for pair in PAIRS]
    check(totals==([1,1,3,1,3,4],[1]*6)[side],'integer counts')
    check([x%2 for x in totals]==bits,'parity')
    # Independent formula based on colored surface Euler numbers.
    a = movie(WEB,path)
    states = frac.raw(frac.section(a,a))
    check(len(states)==(102,108)[side],'surface states')
    cleared = []
    for j,p in enumerate(PAIRS):
        dots = list(PORTS)+[e for x,e in enumerate(PORTS) if x not in p]
        cleared.append(frac.cleared(states,dots))
        if bits[j]:
            mark = tuple(dots.count(PORTS[perm.index(i)]) if perm.index(i)<4 else 0
                         for i in range(7))
            foam.verify(WEB,foam.Certificate(path,mark))
    check(cleared==bits,'cleared fractions')
    return dict(rows=grid,count=totals,bits=bits,states=len(states),layers=layers,
                remaining=res['remaining'],zips=ORDERS[side])


def web_data():
    return dict(ends=geometry(),ports=PORTS,pairs=PAIRS,films=[example(i) for i in (0,1)])


def trial(n,rows,t,stats):
    out = exchange.response(n,rows,t)
    tab = out['table']
    layers = out['layers']
    check(2*len(layers)==pivot.rank(tab),'binary rank')
    check(len(layers)<=out['cofactor_layers']<=len(t)+1,'length bound')
    check(exchange.join(layers,n)==tab,'short form')
    check(exchange.response(n,rows,t[::-1])==out,'order of blanks')
    check(exchange.response(n,rows[::-1],t)==out,'order of factors')
    direct = foam.truncated(rows)
    slots = sorted(set(range(n)).difference(t))
    stats['inputs'] += 1
    stats['max_layers'] = max(stats['max_layers'],len(layers))
    stats['many'] += len(layers)>1
    for a,b in combinations(slots,2):
        target = sum(2<<(2*i) for i in t)+(1<<(2*a))+(1<<(2*b))
        check(bool((tab[a]>>b)&1)==(target in direct),'truncated product')
        stats['pairs'] += 1
    guess = wide.peel(n,rows,t)
    if guess['reason']=='binary':
        check(len(layers)<=1,'accepted contraction')
    if guess['status']=='outside':
        stats['outside'] += 1
        stats['outside_live'] += any(tab)
    d = out['dots']
    check((d is not None)==any(tab),'existence')
    if d is not None:
        check({i for i,x in enumerate(d) if not x}==set(t),'preserve empty disks')
        check(sum((2-x)<<(2*i) for i,x in enumerate(d)) in direct,'actual dots')
        a,b = (i for i,x in enumerate(d) if x==1)
        check((exchange.predict(tab,a,b)==tab)==(len(layers)==1),'forecast criterion')


def test(full):
    rnd = Random(160024)
    stats = Counter()
    for k in range(5):
        for n in range(k+2,9):
            for _ in range(100 if full else 6):
                # Vary density and keep equal rows distinct. Also test zero rows.
                rows = tuple(rnd.randrange(1<<n) for _ in range(2*k+2))
                t = tuple(rnd.sample(range(n),k))
                trial(n,rows,t,stats)
    return dict(stats)


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--full',action='store_true')
    args = arg.parse_args()
    data = web_data()
    saved = json.loads((HERE/'checks/exchange.json').read_bytes())
    check(saved==json.loads(json.dumps(data)),'mismatch in web data')
    print('PASS two movies, all 12 cleared fractions and Lean inputs')
    print('PASS',test(args.full))


if __name__=='__main__':
    main()
