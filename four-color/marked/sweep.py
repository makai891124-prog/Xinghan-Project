"""Sufficient nonvanishing certificate using up to three factors per pivot.

Does not modify fit.json/trials.json. This is a retrospective extension.
A failed pivot order is not an obstruction to other orders, dots or movies.
"""
from __future__ import annotations
from collections import Counter
from functools import reduce
import json
from operator import xor
from pathlib import Path
from random import Random
from foam import Certificate, forms, faces, check, DODECA, find, indices
from sparse import audit, target_bit

BASE=Path(__file__).parent/'checks'


def pivot(fs, i):
    bit = 1 << i
    touching = [m for m in fs if m & bit]
    count = len(touching)
    if count > 3:
        return None
    rest = [m for m in fs if not m & bit]
    if count == 3:
        new = reduce(xor, touching, bit)  # XOR the three residual forms
        if not new:
            return None
        rest.append(new)
    return max(2-count, 0), tuple(sorted(rest))


def sweep(n, fs, limit=1, *, reverse=False):
    """Try first the smallest number of occurrences. Tie break by disk number.
    limit=1 visits one path, higher values allow other pivot choices on failure.
    """
    dead, failures = set(), 0
    def attempt(left, rows):
        nonlocal failures
        if not left:
            return () if not rows else None
        if (left, rows) in dead or failures >= limit:
            return None
        counts=Counter(i for row in rows for i in indices(row))
        valid = sorted(left, key=lambda i: (counts[i], -i if reverse else i))
        for i in valid:
            out = pivot(rows, i)
            if out is None:
                continue
            d, sub = out
            seq = attempt(tuple(j for j in left if j != i), sub)
            if seq is not None:
                return ((i, d),) + seq
            if failures >= limit:
                break
        dead.add((left,rows))
        failures+=1
        return None
    if any(m <= 0 or m >= 1 << n for m in fs):
        return None
    path = attempt(tuple(range(n)), tuple(sorted(fs)))
    if path is None:
        return None
    dots = tuple(dict(path)[i] for i in range(n))
    check(len(fs)+sum(dots)==2*n, 'degree')
    return [i for i,_ in path], dots


def demo():
    sol,_ = find(DODECA)
    c,r,_ = forms(sol.steps)
    order, d = sweep(len(c),r)
    check(target_bit(r,[2-i for i in d]) == 1,'coefficient')
    print('dodecahedron greedy', order,d)
    # A toy three-factor cancellation. Every pivot through the three leaves
    # at x sees zero sum of the residuals, but other orders give a certificate.
    q = [3,5,7]
    check(pivot(q,0) is None, 'expected vanishing leading term')
    u, v = sweep(3,q)
    check(target_bit(q,[2-i for i in v])==1,'alternate coefficient')
    print('toy',q,u,v)
    rng=Random(17001)
    verified=0
    for n in range(1,8):
        for _ in range(120):
            q=[rng.randrange(1,1 << n) for _ in range(rng.randint(0,2*n))]
            p=sweep(n,q)
            if p is not None:
                check(target_bit(q,[2-i for i in p[1]])==1,'random coefficient')
                verified+=1
    print('directly rechecked positive cases',verified,'out of',7*120)


def compare():
    from policy import canonical, signatures, evaluations, relabel, METHODS
    records=json.loads((BASE/'trials.json').read_text(encoding='utf8'))
    check(records['locked']==signatures(),'frozen code required')
    held={tag:(i,vs) for i,(tag,vs) in enumerate(evaluations())}
    answer={}
    accepted=[]
    for method in METHODS:
        first = total = 0
        counts = Counter()
        for row in records['examples']:
            key=row['tag']
            i,vs=held[key]
            check(canonical(vs)==row['key'],'check geometry')
            success=False
            for j,path in enumerate(row['paths'][method]):
                film=tuple(map(tuple,path['steps']))
                seeds,fs,labels=forms(film)
                p=sweep(len(seeds),fs)
                if p is None:
                    counts['inconclusive']+=1
                    continue
                order,dots=p
                g=relabel(vs,20001+i*10+j,bool(j%2))
                cert=Certificate(film,dots)
                a=audit(g,cert)
                check(path['status']!='zero','conflict with first run')
                counts['success']+=1
                first+=int(j==0)
                if not success and method=='geometry':
                    accepted.append(dict(tag=key,attempt=j,vertices=len(vs),rotation=g,
                      steps=film,cups=seeds,factors=fs,order=order,dots=dots,
                      boundary_masks=[labels[k] for k in sorted(labels)],audit=a))
                success=True
            total+=int(success)
        answer[method]=dict(first=first,any=total,counts=dict(counts))
    print(json.dumps(answer,indent=2))
    check(len(accepted)==36,'one geometric certificate for each test input')
    return dict(summary=answer,certificates=accepted)


if __name__=='__main__':
    import argparse
    demo()
    p=argparse.ArgumentParser()
    p.add_argument('--replay', action='store_true')
    p.add_argument('--write', action='store_true')
    args=p.parse_args()
    if args.replay or args.write:
        w=BASE/'sweep.json'
        s=json.dumps(compare(),ensure_ascii=False,separators=(',',':'))+'\n'
        if args.write:
            w.write_bytes(s.encode())
        if args.replay:
            check(w.read_text(encoding='utf8')==s,'replay mismatch')
            print('PASS pivot replay')
