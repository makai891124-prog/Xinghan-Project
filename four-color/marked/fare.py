"""Independent inspection of the indistinguishable classes of single-dot probes.

Use only Python's standard library. Recompute on the concrete shared-edge cube.
"""
from __future__ import annotations
import argparse
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from check_probe import tait
from check_triple import raw
from probe import Return
import listen as L
import hear as H
from foam import check

CUBE=tuple(tait(Return((L.PORTS,)+L.WEB)))
SHEETS={i:L.fill(L.back(i)) for i in range(2,243,3)}
SINGLE=[tuple(int(i==j) for i in range(12)) for j in range(12)]


def read(i,p):
    old=SHEETS[i]
    answer=raw(CUBE,p[:3]+tuple((a+b)%3 for a,b in zip(old,p[3:])))
    check(answer in (0,1),'unclosed answer')
    return answer


def fingerprint(i):
    return ''.join(str(read(i,p)) for p in SINGLE)


def groups(p,q,keys):
    result=defaultdict(list)
    for i in SHEETS:
        if not read(i,p) and not read(i,q):
            result[keys[i]].append(i)
    return result


def probes():
    res={}
    for k in [1,4]:
        for js in combinations_with_replacement(range(12),k):
            p=tuple(js.count(i) for i in range(12))
            if max(p)>2:continue
            res.setdefault(H.target(p),p)
    return res


def replay():
    keys={i:fingerprint(i) for i in SHEETS}
    check(len(CUBE)==24 and len(SHEETS)==81,'size')
    table=probes()
    check(len(table)==81 and set(table)==set(L.back(i) for i in SHEETS),'physical cover')
    for t,p in table.items():
        for i in SHEETS:
            check(read(i,p)==H.projected(L.back(i),t),'projection')
    count=Counter()
    for p in SINGLE:
        a=H.target(p)
        for b,q in table.items():
            if sum(x!=y for x,y in zip(a,b))!=1:continue
            g=groups(p,q,keys)
            shape=tuple(sorted(map(len,g.values())))
            check(sum(shape)==14 and shape[-2]>=2,'two pairs')
            if sum(q)==1:check(shape[-2]>=3,'two triples')
            count[sum(q),shape]+=1
    check(sum(count.values())==96 and sum(n for (k,t),n in count.items() if k==1)==24,'oriented pairs')
    check(len(count)==4 and set(count.values())=={24},'four observed profiles')
    print('ordered pairs and their class sizes',dict(sorted(count.items())))
    sample=groups(SINGLE[0],SINGLE[8],keys)
    check(sample['000111010110']==[92,122,134] and sample['011010100011']==[101,125,131],'triplets')
    for k,a in sorted(sample.items()):print(k,a)
    print('PASS single-dot indistinguishability')


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('edges',nargs='*',type=int,help='two wire numbers, 0 through 11')
    args=cli.parse_args()
    if not args.edges:
        replay()
        return
    if len(args.edges)!=2 or not all(0<=i<12 for i in args.edges):cli.error('expected two edges 0..11')
    i,j=args.edges
    keys={i:fingerprint(i) for i in SHEETS}
    g=groups(SINGLE[i],SINGLE[j],keys)
    print(sum(map(len,g.values())),'states left in group 2')
    for k,a in sorted(g.items()):print(k,a)


if __name__=='__main__':
    main()
