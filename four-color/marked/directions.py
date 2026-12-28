"""Exact certificate search with a moving coordinate frame over F4.

The initial product includes one factor per seed. At each stage translate
a subset together. A row changes exactly when its parity on that subset is
odd. Use three or four hits, counting any real dots. A dropped direction
sums over all four values. No boundary coloring or flat evaluation is input.
"""
from __future__ import annotations
from functools import reduce
from itertools import combinations
from operator import xor
from pathlib import Path
from collections import Counter
import json
from foam import forms, Certificate, check, indices
from sparse import audit
from sweep import sweep

BASE = Path(__file__).parent/'checks'


def with_disks(n, factors):
    return tuple(sorted(list(factors) + [1 << i for i in range(n)]))


def odd(mask, direction):
    return (mask & direction).bit_count() % 2


def project(rows, v):
    """The pivot is the least set bit of v. Repeats of a row are significant."""
    bit = v & -v
    touched = [a for a in rows if odd(a, v)]
    if len(touched) not in (3, 4):
        return None
    result = [a & ~bit for a in rows if not odd(a, v)]
    if len(touched) == 4:
        result.append(reduce(xor, touched) & ~bit)
    if 0 in result:
        return None
    return tuple(sorted(result))


def validate(n, factors, marks, route):
    """Replay from scratch, adding every dot before the first step."""
    check(len(marks)==len(route)==n,'size')
    check(all(type(d) is int and 0 <= d <= 2 for d in marks), 'mark')
    check(len(factors)+sum(marks)==2*n,'degree')
    rows = with_disks(n, factors) + tuple(1<<i for i,d in enumerate(marks) for _ in range(d))
    active = (1<<n)-1
    check(all(type(a) is int and 0<a<=active for a in rows), 'row outside frame')
    hits = []
    for v in route:
        check(type(v) is int and v>0 and v & ~active == 0, 'bad direction')
        hits.append(sum(odd(a,v) for a in rows))
        rows = project(rows, v)
        check(rows is not None, 'invalid sum')
        active ^= v & -v
    check(not active and not rows, 'incomplete')
    return hits


def search(n, factors, width=2, limit=128):
    """Try axes first. Marks can be added on an untouched disk only.

    This last restriction is sufficient, not necessary. Cap the number of
    distinct internal states visited. Set limit=None for exhaustive search
    within this specified rule and the chosen width. A negative outcome
    even then is only about this rule.
    """
    if len(factors)>2*n or any(x<=0 or x>=1<<n for x in factors):
        return None,0,False
    seen = set()
    stopped = False
    def go(active, rows, fresh):
        nonlocal stopped
        if not active:
            return () if not rows else None
        key = (active, rows, fresh)
        if key in seen:
            return None
        if limit is not None and len(seen)>=limit:
            stopped = True
            return None
        seen.add(key)
        m = active.bit_count()
        if len(rows)>3*m or len(rows)+2*fresh.bit_count()<3*m:
            return None
        for w in range(1,min(m,width)+1):
            options = []
            for subset in combinations(indices(active),w):
                v = sum(1<<i for i in subset)
                hits = sum(odd(r,v) for r in rows)
                if hits>4 or hits==0 or (hits<3 and not fresh&v):
                    continue
                extra = max(0,3-hits)
                disk = (fresh&v) & -(fresh&v)
                out = project(rows+(disk,)*extra,v)
                if out is not None:
                    options.append((hits,v,disk,extra,out))
            for hits,v,disk,extra,out in sorted(options):
                z = go(active^(v&-v),out,fresh & ~v)
                if z is not None:
                    return ((v,disk.bit_length()-1,extra),)+z
                if stopped:
                    return None
        return None
    active = (1<<n)-1
    ans = go(active, with_disks(n,factors), active)
    if ans is None:
        return None,len(seen),stopped
    d = [0]*n
    for _,i,k in ans:
        if k:
            d[i]=k
    route = [v for v,_,_ in ans]
    hits = validate(n,factors,d,route)
    return dict(dots=d,route=route,hits=hits),len(seen),stopped


def observed():
    from policy import evaluations,relabel,canonical,signatures
    dataset = json.loads((BASE/'trials.json').read_text(encoding='utf8'))
    check(dataset['locked']==signatures(),'locked code')
    out = []
    summary = Counter()
    for i,(tag,vs) in enumerate(evaluations()):
        row = dataset['examples'][i]
        check(tag==row['tag'] and canonical(vs)==row['key'],'input identity')
        for j,r in enumerate(row['paths']['geometry']):
            film = tuple(tuple(step) for step in r['steps'])
            seeds,fs,labels = forms(film)
            n = len(seeds)
            sol,count,budget = search(n,fs)
            if sol is None:
                print('unresolved',tag,j,count,budget)
                summary['unknown']+=1
                continue
            g = relabel(vs,20001+i*10+j,bool(j%2))
            receipt = audit(g,Certificate(film,tuple(sol['dots'])))
            status = 'axes' if all(v.bit_count()==1 for v in sol['route']) else 'mixed'
            summary[status]+=1
            if sweep(n,fs) is not None:
                continue
            axes,states,cut = search(n,fs,width=1,limit=None)
            check(not cut and axes is None,'an axis-only route exists')
            out.append(dict(tag=tag,attempt=j,source_status=r['status'],rotation=g,steps=film,
                seeds=seeds,factors=fs,boundary_masks=[labels[k] for k in sorted(labels)],
                **sol,states=count,single_states=states,audit=receipt))
    print(dict(summary))
    for x in out:
        print(x['tag'],x['attempt'],'states',x['states'],'single',x['single_states'],
              x['dots'],x['route'])
    return dict(summary=summary,certificates=out)


def test():
    from random import Random
    from foam import truncated
    rng=Random(539102)
    hits=0
    for n in range(1,8):
        for _ in range(140):
            fs=[rng.randrange(1,1<<n) for _ in range(rng.randrange(2*n+1))]
            result,_,_ = search(n,fs,width=2,limit=32)
            if result is not None:
                t = sum((2-d)<<(2*i) for i,d in enumerate(result['dots']))
                check(t in truncated(fs),'bad mixed coefficient')
                hits+=1
    print('synthetic positives checked by full expansion',hits,'of',7*140)


if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser()
    ap.add_argument('--write',action='store_true')
    ap.add_argument('--replay',action='store_true')
    args=ap.parse_args()
    test()
    if args.write or args.replay:
        z=json.dumps(observed(),ensure_ascii=False,separators=(',',':'))+'\n'
        dst=BASE/'directions.json'
        if args.write:
            dst.write_bytes(z.encode())
        if args.replay:
            check(dst.read_bytes()==z.encode(),'different replay')
            print('PASS moving coordinates')
