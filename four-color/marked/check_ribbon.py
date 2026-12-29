"""Independent tests for an omitted, cancelled, or living band."""
from collections import Counter
from itertools import product,combinations
from random import Random
import argparse
import hashlib

import ribbon as R
from foam import check
from probe import Return
from check_probe import direct,tait
from examples import cases
from needle import evaluate


def literal(g):
    # Try edge subsets. No matching recursion or cycle grouping.
    for t in combinations(range(g.n),len(g.stars)//2):
        if all(sum(x in t for x in v)==1 for v in g.stars):
            yield t


def small(g,name,rng):
    colors=list(tait(g))
    covers=list(R.all_matchings(g.stars))
    check(len(covers)==len(set(covers)),'duplicate matching')
    if g.n<=15:
        check(set(covers)==set(literal(g)),'all centers')
    rows=[]
    sizes=Counter()
    for M in covers:
        groups=R.circuits(g.stars,M)
        compatible=[c for c in colors if all(c[x]==0 for x in M)]
        sizes[len(groups) if compatible else -1]+=1
        valid=all(len(z)%2==0 for z in groups)
        check(len(compatible)==(2**len(groups) if valid else 0),'legal assignments per orbit')
        sol=R.solve(g.stars,M)
        if compatible:
            check(sol['status']=='ok' and len(groups)==sum(sol['seed']),'constructor')
            check(direct(colors,sol['d'])==1,'direct full sum')
            check(tuple(e for e in M if sol['seed'][e])==(),'extra center')
            for ring in groups:
                d=list(sol['seed'])
                d[ring[0]]=0
                check(not direct(compatible,d),'missed one group')
        else:
            check(sol['status']=='odd' and sol['odd'],'odd remainder')
        rows.append((M,groups,compatible))
    check(sum(len(c) for M,groups,c in rows)==len(colors),'one matching for each assignment')
    tests=[[rng.randrange(3) for _ in range(g.n)] for _ in range(50)]
    for d in tests:
        y=0
        for M,groups,compatible in rows:
            pooled=R.contributes(groups,d)
            check(pooled==direct(compatible,d),'per matching')
            y^=pooled
        check(y==g.read(d)==direct(colors,d),'full parity')
    print(name,len(colors),len(covers),sorted(sizes.items()))


def cube():
    s,M=R.cubes(1)
    g=Return(s)
    colors=list(tait(g))
    traces=[]
    for x in ((),(0,),(8,),(0,8),(0,1,8),(0,2,8)):
        live=[]
        for k in product(range(3),repeat=4):
            d=tuple(k[e-4] if e in M else int(e in x) for e in range(12))
            if direct(colors,d):live.append(k)
        traces.append(len(live))
    check(traces==[12,12,12,15,12,15],'pool cancellation examples')
    check(direct(colors,(0,0,0,0,0,0,1,2,0,0,0,0))==1,'single reading without a rim dot')
    d=R.solve(s,M)['d']
    check(d==(1,0,0,0,0,0,2,2,1,0,0,0),'ordered descent')
    check(R.count(s,d)==dict(total=9,even=9,hits=3,reading=1),'three yes')
    print('cube 81 completions each',traces)


def full_cube():
    s,M=R.cubes(1)
    g=Return(s)
    colors=list(tait(g))
    # Split weights by first and last six edges. This path never groups cycles.
    def half(d,k):
        return [sum(x*y for x,y in zip(d,c[k:k+6]))%3 for c in colors]
    words=list(product(range(3),repeat=6))
    left=[half(d,0) for d in words]
    right=[half(d,6) for d in words]
    mul=[[1+(a+b)%3 for b in range(3)] for a in range(3)]
    raw=bytearray()
    for x in left:
        for y in right:
            v=0
            for i,j in zip(x,y):v^=mul[i][j]
            raw.append(v)
    check(set(raw)=={0,1},'binary values')
    by_edge=[3**(11-e) for e in range(12)]
    recomposed=bytearray(len(raw))
    for m in literal(g):
        rest=sorted(set(range(12))-set(m))
        offsets=[sum(a*by_edge[i] for a,i in zip(row,m)) for row in product(range(3),repeat=4)]
        rings=R.circuits(s,m)
        for w in product(range(3),repeat=8):
            base=sum(a*by_edge[i] for a,i in zip(w,rest))
            d=[0]*12
            for i,x in zip(rest,w):d[i]=x
            predicted=R.contributes(rings,d)
            total=0
            for j in offsets:
                total^=raw[base+j]
                recomposed[base+j]^=predicted
            check(total==predicted,'all 81 extensions on each of 9 matchings')
    check(raw==recomposed,'every original twelve-edge reading')
    print('cube full',len(raw),sum(raw),'pools',9*3**8,'sha256',hashlib.sha256(raw).hexdigest())


def main(full):
    rng=Random(31673)
    for name,g in cases().items():
        if name in ('circle','loops'):continue
        small(g,name,rng)
    cube()
    check(R.solve(R.cubes(1)[0],(4,5,6,7))['status']=='ok','cube')
    for s,m in [(((0,1,2),),()),(R.cubes(1)[0],(5,)),(R.cubes(1)[0],(4,4,5,6,7))]:
        try:R.circuits(s,m)
        except ValueError:continue
        raise AssertionError('malformed input')
    if full:
        full_cube()
        row=R.demo(1001)
        check((row['nodes'],row['cycles'],row['dots'],row['marked'])==(8008,2002,3003,3002),'chain')
    else:row=R.demo(10)
    print('PASS',row)


if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--full',action='store_true')
    main(a.parse_args().full)
