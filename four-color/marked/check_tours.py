"""Independent checks of the eight signatures and the alignment code.

A separate exact evaluation uses colored facets after the algebraic predictions.
All operations are local. The Lean declarations are checked by Lean/verify.py.
"""
from pathlib import Path
from ast import literal_eval
from collections import Counter
from itertools import combinations, product
from random import Random
import json

import check_exchange as ex
import check_moments as frac
from foam import check, forms, indices
from moments import movie
from exchange import response
import tours

HERE = Path(__file__).resolve().parent
PORTS = (8,11,23)
PAIRS = tuple(combinations(range(3),2))


def table(n,code):
    out = [0]*n
    pairs = tuple(combinations(range(n),2))
    check(len(code)==len(pairs),'bad code length')
    for (i,j),x in zip(pairs,code):
        out[i] |= x<<j
        out[j] |= x<<i
    return tuple(out)


def lean_sample(i):
    f = (HERE.parent/'Lean/FifteenCompassAtlas.lean').read_text('utf8')
    s = f.split('def sample'+str(i)+' : Exhibit := ⟨')[1].split('⟩')[0]
    return literal_eval('('+s+')')


def example(i,z):
    check(z['order'][:2]==[0,4],'prefix')
    path = ex.film(z['order'])
    seeds,raw,tags = forms(path)
    check(len(seeds)==6 and len(raw)==8,'movie size')
    check(all(tags[p].bit_count()==1 for p in PORTS),'visibility')
    reg = [tags[p].bit_length()-1 for p in PORTS]
    check(len(set(reg))==3,'ports distinct')
    reg += sorted(set(range(6)).difference(reg))
    def remap(mask):
        return sorted(reg.index(j) for j in indices(mask))
    rows = [remap(mask) for mask in raw]
    labels = [remap(tags[e]) for e in range(24)]
    check([labels[x] for x in PORTS]==[[0],[1],[2]],'physical interface')
    check((rows,labels)==(z['rows'],z['tags'])==lean_sample(i),'Lean rows and labels')
    check(z['prefix']==[5,4 if sum(4 in v for v in rows)<=3 else 3],'empty order')
    pred = response(6,[sum(1<<a for a in v) for v in rows],(5,4,3))
    w = pred['table'][:3]
    code = [int(b) for b in format(i,'03b')]
    check(code==z['read'] and table(3,code)==w,'three readings')
    count = Counter(tuple(v.count(j) for j in range(6)) for v in product(*rows))
    values = [count[tuple(int(h in pair) for h in range(3))+(2,2,2)] for pair in PAIRS]
    check(values==z['count'] and [x%2 for x in values]==code,'multiplicities')
    a = movie(ex.WEB,path)
    terms = frac.raw(frac.section(a,a))
    check(len(terms)==z['states'],'number of surface records')
    # AB, AC, BC have a second dot at C, B, A respectively.
    cleared = [frac.cleared(terms,PORTS+(p,)) for p in reversed(PORTS)]
    check(cleared==code,'cleared fractions')
    return w


def cycles():
    ex.geometry()
    data = json.loads((HERE/'checks/tours.json').read_bytes())
    check(len(data)==8,'need all eight signatures')
    grids = [example(i,z) for i,z in enumerate(data)]
    for (i,u),(j,v) in combinations(enumerate(grids),2):
        eq = i.bit_count()%2==j.bit_count()%2
        check((tours.anchored(u,0)==tours.anchored(v,0))==eq,'anchor')
        t = tours.align(3,[(x,y,tours.bit(u,x,y)^tours.bit(v,x,y)) for x,y in PAIRS])
        check(bool(t.conflict)!=eq,'signed equivalence')
    a,b = (table(4,w) for w in ((0,1,1,1,1,1),(1,1,1,1,1,1)))
    for w in (a,b):
        check(len(tours.shortest_history(w,2))==1,'one plane')
    check(not tours.exact_for(a,tours.shortest_history(b,2),'loops'),'wrong loop')
    check(tours.exact_for(b,tours.shortest_history(b,2),'loops'),'loop preservation')
    check(not tours.exact_for(b,tours.shortest_history(b,2),'raw'),'absolute value lost')
    return sum(z['states'] for z in data)


def cert(rows,seq):
    check(len(seq)>0 and all(0<=j<len(rows) for j in seq),'conflict indices')
    check(sum(rows[j][2] for j in seq)%2==1,'even conflict')
    for start in rows[seq[0]][:2]:
        x = start
        for j in seq:
            a,b,_ = rows[j]
            if x not in (a,b):
                break
            x = a+b-x
        else:
            if x==start:
                return True
    return False


def trial(rnd,n,stats):
    base = [rnd.randrange(2) for i in range(n)]
    constraints = []
    for _ in range(rnd.randrange(3*n+1)):
        i,j = rnd.randrange(n),rnd.randrange(n)
        constraints.append((i,j,base[i]^base[j]^int(rnd.randrange(7)==0)))
    ans = tours.align(n,constraints)
    solutions = [s for s in product((0,1),repeat=n)
                 if all(s[a]^s[b]==x for a,b,x in constraints)]
    check(bool(ans.conflict)!=bool(solutions),'feasibility')
    if solutions:
        check(ans.labels in solutions,'shared calibration')
        for i,j in combinations(range(n),2):
            possible = {s[i]^s[j] for s in solutions}
            got = ans.ask(i,j)
            check(({0,1} if got is None else {got})==possible,'extension')
            stats['underdetermined' if got is None else 'forced'] += 1
    else:
        check(cert(constraints,ans.conflict),'nonclosed conflict')
        stats['contradictions'] += 1

    w = table(n,[rnd.randrange(2) for _ in combinations(range(n),2)])
    anchor = rnd.randrange(n)
    ref = tours.anchored(w,anchor)
    layers = tours.shortest_history(w,anchor)
    check(tours.exact_for(w,layers,'loops'),'incorrect compression')
    check(len({len(tours.shortest_history(w,i)) for i in range(n)})==1,'origin dependence')
    for _ in range(8):
        path = [rnd.randrange(n) for _ in range(rnd.randrange(1,32))]
        expected = sum(tours.bit(w,i,j) for i,j in zip(path,path[1:]+path[:1]))%2
        check(tours.read_history(layers,path)==expected,'integer area')
        stats['loops'] += 1
    asks = []
    def one(i,j):
        asks.append((i,j))
        return tours.bit(w,i,j)
    hit = tours.winner(n,one,lambda r,i,j: tours.bit(ref,i,j),anchor)
    check(len(asks)<=(2 if any(ref) else n-1),'query cost')
    check(bool(hit)==any(w) and (hit is None or tours.bit(w,*hit)==1),'chosen position')


def main():
    print('PASS same graph, three ports, 8 codes, 24 fractions,',cycles(),'records')
    stats = Counter()
    rnd = Random(824121)
    for n in range(1,9):
        for _ in range(160):
            trial(rnd,n,stats)
    print('PASS 1280 signed tests',dict(stats))


if __name__=='__main__':
    main()
