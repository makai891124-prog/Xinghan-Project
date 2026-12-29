"""Regression examples and independent coefficient expansion on small products.

Run with --full for more random comparisons. No model, hardware or prior
solutions are involved in these checks.
"""
from __future__ import annotations
import argparse
from collections import Counter
from itertools import combinations
from random import Random

from foam import check, truncated, indices
import pivot
import wide


def decode(n,t):
    return tuple(2-((t>>(2*i))&3) for i in range(n))


def support(d):
    return sum(1<<i for i,v in enumerate(d) if v==0)


def examples():
    r = (3,5,9,15)
    hit = wide.peel(4,r,[0])
    check(hit['status']=='one' and hit['dots']==(0,1,1,2),'four-row example')
    check(len(hit['moves'])==1 and len(hit['moves'][0]['packet']['a'])==2,'four touched')
    t = [decode(4,w) for w in truncated(r) if support(decode(4,w))==1]
    check(sorted(t)==[(0,1,1,2),(0,1,2,1),(0,2,1,1)],'placements')
    # Multiplicities matter. Ignoring duplicate rows would incorrectly accept.
    miss = (3,3,7,5)
    check(wide.last(3,miss,2,7)['status']=='no','missed dependency')
    # x,y simultaneously empty. Both occur four times, neither localized.
    hard = (3,5,7,10,11)
    check(wide.peel(4,hard,[0,1])['status']=='outside','unsupported')
    t = [decode(4,v) for v in truncated(hard) if support(decode(4,v))==3]
    check(sorted(t)==[(0,0,1,2),(0,0,2,1)],'unsupported and feasible')
    check(wide.last(3,(1,2,4),0,7)['status']=='outside','full rank without relation')
    # Combine independent blocks to check arbitrarily many wide moves.
    for k in [1,2,3,17]:
        rows = tuple(v<<(4*i) for i in range(k) for v in r)
        ans = wide.peel(4*k,rows,range(0,4*k,4))
        check(ans['dots']==(0,1,1,2)*k,'stacked example')
        check(len(ans['moves'])==k and all(t['hits']==4 for t in ans['moves']),'wide count')


def trial(n,rows,stats):
    full = (1<<n)-1
    truth = {decode(n,v) for v in truncated(rows)}
    supports = {support(d) for d in truth}
    dep = wide.relation(rows)
    check((dep is None)==(len(rows)==pivot.rank(rows)),'dependency finder')
    for x in range(n):
        v = wide.last(n,rows,x,full)
        if dep is not None:
            yes = v['status']=='one'
            check(yes==((1<<x) in supports),'last equivalence')
            if yes:
                check(v['dots'] in truth,'last table')
            stats['last'] += 1
    v = wide.complete(n,rows,())
    check((v['status']=='one')==any(t.bit_count()<=1 for t in supports),'zero or one')
    q = wide.offer(n,rows)
    if q['status']=='one':
        check(q['dots'] in truth,'proposal')
    for t in range(1<<n):
        z = tuple(indices(t))
        out = wide.peel(n,rows,z)
        status = out['status']
        stats['sets'] += 1
        if status=='outside':
            stats['outside'] += 1
            stats['outside_live'] += int(t in supports)
            continue
        check((status=='one')==(t in supports),'set decision')
        if status=='one':
            check(out['dots'] in truth,'witness')
        wide_count = sum(type(m) is dict for m in out['moves'])
        if wide_count and status=='one':
            stats['live_wide'] += 1
        if out['reason']!='binary':
            continue
        single = len(rows)-2*len(z)
        for ones in combinations(indices(full^t),single):
            d = tuple(0 if i in z else 1 if i in ones else 2 for i in range(n))
            v = wide.inspect(n,rows,out['moves'],d)
            check((v['status']=='one')==(d in truth),'prescribed digits')
            stats['fixed'] += 1


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--full',action='store_true')
    args = ap.parse_args()
    examples()
    rng = Random(489152)
    stats = Counter()
    for n in range(1,8):
        for j in range(400 if args.full else 30):
            m = rng.randrange(2*n+1)
            rows = [rng.randrange(0 if j%7==0 else 1,1<<n) for _ in range(m)]
            if j%3==0 and m>=2:
                rows[-1] = pivot.reduce(pivot.xor,rows[:-1])
            trial(n,tuple(rows),stats)
            stats['products'] += 1
    print('PASS wide',dict(stats))


if __name__=='__main__':
    main()
