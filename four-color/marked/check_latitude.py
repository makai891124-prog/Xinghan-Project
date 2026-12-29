"""Independent audits for the sign repair and the two-pass dot constructor."""
import argparse
import hashlib
from collections import Counter
from itertools import product
from random import Random

from check_probe import direct,tait,alternate,matchings
from foam import check
from latitude import (belts,oriented,groups,compile_plan,decode,turn,
                      centers,position,heal,initial,move,program)
from needle import generate,setup,evaluate,schedule,choose
from probe import Return


def bitstrings(n):
    return product((0,1),repeat=n)


def reject(f,*args):
    try:
        f(*args)
    except ValueError:
        return
    raise AssertionError(f.__name__)


def possible(E,p):
    """No transport, no orbit grouping. Assign the second bits from scratch."""
    earlier = [[] for _ in p]
    for a,b in E:
        if p[a]==p[b]:
            earlier[b].append(a)

    def solve(q):
        if len(q)==len(p):
            yield q
            return
        for x in (0,1):
            if all(x!=q[j] for j in earlier[len(q)]):
                yield from solve(q+(x,))
    return tuple(solve(()))


def check_signs(n,k):
    ts = belts(n,k)
    E = tuple(sorted((a,b) for a,b in oriented(ts) if a<b))
    N = n*k+2
    z = initial(n,k)
    costs = Counter()
    table = {}
    plans = set()
    seen = set()
    for p in bitstrings(N):
        Q = possible(E,p)
        table[p] = Q
        M = centers(ts,p)
        a = groups(N,ts,M)
        check(bool(Q)==(a['reason']=='ok'),'grouping decision')
        for q in Q:
            cost = sum(x!=y for x,y in zip(z,p))
            costs[cost] += 1
            if cost<=k:
                x,bits,t = decode(n,p,q)
                plans.add((x,bits,t))
                check(compile_plan(n,x,bits,t)==(p,q),'decoder')
        if Q and p[0]==0:
            observed = {tuple(position(p,q,i,j) for i,j in E) for q in Q}
            check(len(observed)==2**len(a['bands']),'independent bands')
            all_moves = set()
            for choose_row in bitstrings(len(a['bands'])):
                which = tuple(j for j,y in enumerate(choose_row) if y)
                u,w = move(N,ts,M,which)
                entries = tuple(position(u,w,i,j) for i,j in E)
                flip = {e for j in which for e in a['bands'][j]}
                for e,v in zip(E,entries):
                    i,j = e
                    base = position(a['p'],a['q'],i,j)
                    check(v==(-base if e in flip else base)==-position(u,w,j,i),'actual flip')
                all_moves.add(entries)
            check(all_moves==observed,'complete set of positions')
            seen.add(len(a['bands']))
    check(min(costs)==k and costs[k]==4*n*2**(k-1)==len(plans),'minimum')
    reasons = Counter()
    for p in table:
        for i in range(N):
            why,u = heal(N,E,p,i)
            reasons[why] += 1
            f = p[:i]+(1-p[i],)+p[i+1:]
            check((why=='ok')==bool(table[f]),'one-site repair decision')
            if why=='ok':
                check(u in table[f],'new second bit table')
    return (n,k),costs[k],sorted(seen),dict(reasons)


def verify_rows(n,k,x,bits):
    p,q = compile_plan(n,x,bits)
    stars,M,tip,E = setup(n,k,x,bits)
    check(all((i in M)==(p[a]==p[b]) for i,(a,b) in enumerate(E)),'edge names')
    ts = belts(n,k)
    check(len(stars)==2*n*k and len(E)==3*n*k and len(M)==n*k,'size')
    a = groups(len(p),ts,centers(ts,p))
    check(len(a['bands'])==1 and len(set(a['components']))==2,'connected')
    check(len(a['bands'][0])==len(stars),'one circuit through all stars')
    check(all(p[i]!=p[j] or q[i]!=q[j] for i,j in E),'valid signs')
    check(decode(n,p,q)==(x,tuple(bits),(0,0)),'recovered route')
    return stars,M,tip,E


def audit(n,k,x,bits,whole=False):
    stars,M,tip,E = verify_rows(n,k,x,bits)
    row = generate(n,k,x,bits)
    g = Return(stars)
    T = tuple(tait(g))
    cycles = list(matchings(g))
    d = [0]*g.n
    d[tip] = 1
    r = set(M)
    check(len([c for c in T if all(c[i]==0 for i in M)])==2,'two directions')
    for i,got in row['trace']:
        r.remove(i)
        locked = [c for c in T if all(c[j]==0 for j in r)]
        for j in range(3):
            d[i] = j
            check(got[j]==direct(locked,d),'conditional branch')
        d[i] = got.index(1)
    check(not r and tuple(d)==row['d'] and not sum(d)%3,'trace')
    check(all(d[i]==int(i==tip) for i in range(g.n) if i not in M),'scope')
    check(direct(T,d)==1==evaluate(stars,d)==alternate(g,cycles,d),'final GF4')
    check(evaluate(stars[::-1],d)==1,'back to front')
    if k*n<=10:
        check(g.read(d)==1,'translation algebra')
    if n==3 and k==1 and x==0:
        order = [u for cut in schedule(stars) for u in cut[2]]
        check([d[i] for i in order]==[0,0,0,1,0,0,2,0,0],'Lean trial')
    if whole:
        total = 0
        for v in product(range(3),repeat=len(M)):
            for i,a in zip(sorted(M),v):
                d[i] = a
            total += g.read(d)
        check(total%2==1,'complete pool')
        print('whole pool',n,k,total,'of',3**len(M),'Tait',len(T))
    return len(row['trace'])*3


# Expected digest of 59049 bytes (0/1). Independently re-computed in the browser
# by a 10-leg ternary transform, in the same address order.
DIGEST = (
    '1e0bbb992c278ce696ac1d76a47740c121cca3297e229c23992b79a3c4f7605f',
    '6361d9d79c406e4f43e444a4096dd9dc77bb0169312337372267506d9d639137',
    'bda58b6890d302487cb6f6e76d391c5c0307218f16136b1f3810964118762cbb',
    'c1c36f12a161e4f02b5e01c172bd7924019f037d6fd73433d7cea7755587c801',
)


def spectrum(x,path):
    stars,M,tip,E = setup(5,2,0,(path,))
    g = Return(stars)
    order = tuple(e for cut in schedule(stars) for e in cut[2] if e in M)
    z = bytearray()
    d = [0]*len(E)
    d[tip] = x
    for a in range(3**10):
        for j,e in enumerate(order):
            d[e] = a//3**j%3
        z.append(g.read(d))
    check(sum(z)==(9369 if x else 8802),'exit count')
    digest = hashlib.sha256(z).hexdigest()
    check(digest==DIGEST[2*(1-path)+(1-x)],'address order')
    print('spectrum',path,x,sum(z),digest)


def scales(n,k):
    stars,M,tip,E = setup(n,k)
    row = generate(n,k)
    d = row['d']
    check(row['width']<=n+2 and len(row['trace'])==len(M),'width')
    check(d[tip]==1 and all(not v or i==tip or i in M for i,v in enumerate(d)),'scope')
    check(sum(d)%3==0 and evaluate(stars[::-1],d)==1,'backwards')
    print('scale',n,k,len(stars),len(M),row['width'],row['left'],row['right'],
          sum(d),sum(bool(i) for i in d))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true')
    full = parser.parse_args().full
    for n,k in [(3,1),(5,1),(3,2)]+([(5,2),(3,3)] if full else []):
        print('all signs',check_signs(n,k))
    calls = 0
    for n,k in ((3,1),(5,1),(3,2),(5,2)):
        for x in range(n):
            for bits in bitstrings(k-1):
                calls += audit(n,k,x,bits,x==0 and all(bits) and (full or k*n<=6))
    print('conditional GF4 comparisons',calls)
    rng = Random(201205)
    for n,k in [(5,21),(7,13),(9,89)]:
        verify_rows(n,k,rng.randrange(n),tuple(rng.randrange(2) for _ in range(k-1)))
    state = (0,0)
    for steps in range(1,21):
        state = turn(state,1)
        check((state==(0,0))==(steps%4==0),'quarter turn')
        check((program(5,0,[1]*steps)[-1]==0)==(steps%5==0),'column')
    reject(program,4,0,())
    reject(decode,3,(1,0,0,1,1),(0,0,0,0,0))
    reject(generate,5,3,0,(1,))
    reject(choose,[(0,1,2),(0,1,2)],{0,1},[0]*3)
    reject(evaluate,[(0,0,1),(1,2,2)],[0]*3)
    stars,M,_,E = setup(5,2)
    check(choose(stars,M,[0]*len(E)) is None,'without the anchor')
    scales(5,21)
    if full:
        for path in (1,0):
            for x in (1,0):
                spectrum(x,path)
        scales(5,1001)
        scales(9,89)
    print('PASS latitude')


if __name__=='__main__':
    main()
