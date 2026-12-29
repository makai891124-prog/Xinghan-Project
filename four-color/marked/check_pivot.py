"""Cross-check on real movies and small formal linear forms. No external calls."""
from collections import Counter
from itertools import product, combinations
from pathlib import Path
from random import Random
import json
import argparse

import foam
from foam import check
import pivot
import twig
import check_twig
import spheres
import moments
import check_moments as frac


def small():
    """Compare to direct expansion. Width is tested at the moment a column is used."""
    rng = Random(80151)
    tests = Counter()
    for n in range(1,7):
        for _ in range(28):
            f = [rng.randrange(1,1<<n) for _ in range(rng.randrange(2*n+1))]
            terms = foam.truncated(f)
            tables = {}
            for d in product(range(3),repeat=n):
                if sum(d)+len(f)!=2*n:
                    continue
                v = sum((2-x)<<(2*i) for i,x in enumerate(d)) in terms
                a = pivot.read(n,f,d)
                tests['degree_tables']+=1
                if a['status'] != 'outside':
                    check(v==(a['status']=='one'),'fixed table')
                    tests['covered']+=1
                key = tuple(i for i in range(n) if d[i]==0)
                tables[key] = tables.get(key,False) or v
            for mask in range(1<<n):
                z = tuple(foam.indices(mask))
                order = pivot.order(n,f,z)
                r = pivot.control(n,f,order)
                tests['supports']+=1
                if r['status'] == 'outside':
                    tests['outside']+=1
                    continue
                check(tables.get(z,False)==(r['status']=='one'),'existence')
                if r['status']=='one':
                    t = sum((2-x)<<(2*i) for i,x in enumerate(r['dots']))
                    check(t in terms,'constructed dots')
                    tests['positive']+=1
    check(pivot.control(3,[1,3,5,7],[0])['status']=='outside','wide regression')
    check(pivot.control(3,[1,1,1,1],[2,0])['status']=='no','early zero')
    return tests


def football(full=False):
    ts = spheres.belts(5,2)
    r = twig.rotation(spheres.dual(ts))
    p,net,c,_ = twig.cut_corners(ts)
    rows = tuple((1<<i)|(1<<j) for i,l in enumerate(r) for j in l if i<j)
    m = moments.movie(net,c.steps)
    raw = frac.raw(frac.section(m,m))
    side = {e:i+30 for i,e in enumerate(sorted(spheres.oriented(ts)))}
    loc = [side[b,c] for a,b,c in ts]
    check(len(raw)==7200 and all(m.labels[e].bit_count()==1 for e in loc), 'disk addresses')
    check(len({m.labels[e] for e in loc})==20,'distinct disk locations')
    check(Counter(m.labels[loc[i]] ^ m.labels[loc[j]] for i,l in enumerate(r)
                  for j in l if i<j)==Counter(foam.forms(c.steps)[1]), 'wrong pairs')
    path = p.blocks[0][1]
    check(p.blocks[0][2]==9 and all(y in r[x] for x,y in zip(path,path[1:])), 'tree')
    pairs = tuple(combinations(r[9],2))
    results = []
    stats = Counter()
    for i,d in enumerate(p.dots):
        for j,b in enumerate(p.dots):
            if not d or b==2 or i==j:
                continue
            t = list(p.dots)
            t[i] -= 1
            t[j] += 1
            z = [k for k,d in enumerate(t) if not d]
            a = pivot.control(20,rows,z,t)
            y = pivot.control(20,rows,z)
            count = check_twig.choices(r,twig.Plan((),tuple(t)))
            check(a['status']==('one' if count%2 else 'no'),'endpoint count')
            if i==9:
                check(count==sum(j in path[min(path.index(u),path.index(v)):
                    max(path.index(u),path.index(v))+1] for u,v in pairs),'three paths')
            if full or (i,j) in ((9,2),(9,8),(9,10),(4,2)):
                edges = [e for e,k in zip(loc,t) for _ in range(k)]
                check(frac.cleared(raw,edges)==count%2,'raw move')
            if count%2:
                check(y['status']=='one','lost support')
                verdict = 'live'
            elif y['status']=='one':
                verdict = 'repair'
            else:
                check(y['status']=='no','unexpected width')
                verdict = 'none'
            stats[verdict]+=1
            fixed = []
            if verdict=='repair':
                fixed = y['dots']
                n = check_twig.choices(r,twig.Plan((),fixed))
                check(n%2,'repair should be odd')
                if full or (i,j)==(4,2):
                    edges = [e for e,k in zip(loc,fixed) for _ in range(k)]
                    check(frac.cleared(raw,edges)==1,'raw repair')
            results.append([i,j,count,verdict,fixed])
    check(stats=={'live':48,'repair':38,'none':77},'single moves')
    return dict(stats=stats,addresses=loc,moves=results)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--full',action='store_true',help='clear all denominators on moves and repairs')
    ap.add_argument('--write',action='store_true')
    args = ap.parse_args()
    a = small()
    b = football(args.full)
    raw = (json.dumps(dict(small=a,football=b),sort_keys=True,separators=(',',':'))+'\n').encode()
    p = Path(__file__).parent/'checks'/'pivot.json'
    if args.write:
        p.write_bytes(raw)
    check(p.read_bytes()==raw,'record mismatch')
    print('PASS pivot',dict(a),b['stats'],'all fractions' if args.full else 'selected fractions')


if __name__=='__main__':
    main()
