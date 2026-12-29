"""Predeclared crossover of disk selection and the timing51 policy tree.

Offline. No submitted jobs. Historical inputs are excluded by rotation word.
A film is fixed before the disk rules see the rows. No alternate film on failure.
"""
from __future__ import annotations
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import hashlib
import json
from pathlib import Path
from random import Random
import os

from foam import check, forms, faces, indices
from spheres import belts, flipped, dual, relabel
from challenge import key
from cut_study import half, prior
import pivot

HERE = Path(__file__).resolve().parent
BASE = HERE/'checks'
SOURCES = ('spheres.py','foam.py','policy.py','challenge.py','guard.py','cut_study.py',
           'pivot.py','disk_tree.py','disk_trial.py','disk-plan.md')
FILES = ('challenge-plan','guard-plan','cuts-plan','panel30')
FEATURES = ('disks','rows','deficit','mass','capacity','unused','once','twice','three',
            'wide','row_width','column_height','duplicates','options','different',
            'best_decrease','worst_decrease','most_unlock','min_overlap','used')
WIDTH = 4
STAGES = ('train','test','larger')
SIZES = (192,96,96)
ROUTES = ('axis','static','early','adaptive')


def dump(data):
    return (json.dumps(data,sort_keys=True,separators=(',',':'))+'\n').encode()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def load(name):
    return json.loads((BASE/(name+'.json')).read_bytes())


def make(m):
    t = flipped(belts(m['n'],m['k']),m['flips'],m['seed'],m['floor'])
    return relabel(dual(t),m['frame'],m['reverse'])


def fresh():
    known = prior()
    known.update(x['key'] for x in load('cuts-plan')['items'])
    for block,num in enumerate(SIZES):
        for floor in (3,4,5):
            used = 0
            for j in range(1000):
                size = j % 8
                n = (6 if block<2 else 8) + size%4
                k = (4 if block<2 else 6) + size//4
                seed = 22190000+100000*block+10000*floor+j
                meta = dict(n=n,k=k,flips=22+(j*19)%47,floor=floor,
                            seed=seed,frame=seed+3000000,reverse=bool(used%2))
                g = make(meta)
                h = key(g)
                if h in known:
                    continue
                known.add(h)
                meta.update(group=STAGES[block],serial=used,key=h,vertices=len(g))
                yield meta
                used += 1
                if used == num//3:
                    break
            check(used==num//3,'distinct graphs')


def signatures():
    return {p:digest((HERE/p).read_bytes()) for p in SOURCES} | {
        name:digest((BASE/(name+'.json')).read_bytes()) for name in FILES}


def lock():
    return dict(schema=1,files=signatures(),features=FEATURES,sizes=SIZES,items=list(fresh()))


def encode(rows,n,seed):
    perm = list(range(n))
    rng = Random(seed)
    rng.shuffle(perm)
    values = [sum(1<<perm[i] for i in indices(row)) for row in rows]
    rng.shuffle(values)
    return tuple(perm),tuple(values)


def heights(live,rows):
    cnt = Counter(i for r in rows for i in indices(r))
    return [cnt[i] for i in indices(live)]


def probe(rows,live):
    """One common operation menu, four priority orders. No computed continuation."""
    cols = heights(live,rows)
    n = live.bit_count()
    m = len(rows)
    gap = m-pivot.rank(rows)
    wide = sum(i>=4 for i in cols)
    opts = []
    tests = 0
    if gap and 0 not in rows and m<=2*n:
        for i,k in zip(indices(live),cols,strict=True):
            if k not in (2,3):
                continue
            tests += 1
            st,rem,_ = pivot.step(rows,i)
            check(st=='ok','trial merge')
            if 0 in rem:
                continue
            # All observations use just one proposed disk removal.
            nxt = live^(1<<i)
            dest = heights(nxt,rem)
            unlock = wide-sum(t>=4 for t in dest)
            scarcity = sum(t in (0,1) for t in dest)
            overlap = len(rem)-len(set(rem))
            delta = gap-(len(rem)-pivot.rank(rem))
            size = rem[0].bit_count() if k==3 else 0
            priorities = ((k,-delta,size,i),
                          (-k,size,-delta,overlap,i),
                          (-delta,overlap,scarcity,-unlock,k,i),
                          (-unlock,scarcity,overlap,-delta,size,i))
            opts.append((priorities,i,rem,delta,unlock,overlap))
    picks = [min(opts,key=lambda u:u[0][j]) for j in range(WIDTH)] if opts else []
    features = [n,m,gap,sum(cols),2*n-m,cols.count(0),cols.count(1),cols.count(2),cols.count(3),
                wide,max((a.bit_count() for a in rows),default=0),max(cols,default=0),
                m-len(set(rows)),len(opts),len({r[1] for r in picks}),
                max((o[3] for o in opts),default=0),min((o[3] for o in opts),default=0),
                max((o[4] for o in opts),default=0),min((o[5] for o in opts),default=0)]
    return features,[(i,r) for _,i,r,*_ in picks],tests


def explore(n,base):
    """Cache identical states to build the counterfactual panel. Charge logical work."""
    @lru_cache(maxsize=None)
    def at(rows,live):
        q,p,k = probe(rows,live)
        return q+[n-live.bit_count()],p,k

    def branch(state,j,limit):
        rows,live,order,tests = state
        while len(order)<limit:
            sig,opts,t = at(rows,live)
            if not opts:
                break
            tests += t
            i,rows = opts[j]
            live ^= 1<<i
            order += (i,)
        return rows,live,order,tests

    x = base,(1<<n)-1,(),0
    root = at(*x[:2])[0]
    stop = max(1,(root[2]+1)//2)
    late,paths = [],[]
    for i in range(WIDTH):
        mid = branch(x,i,stop)
        late.append(at(*mid[:2])[0])
        for j in range(WIDTH):
            r,v,z,charge = branch(mid,j,n)
            feats,_,last = at(r,v)
            found = feats[2]==0
            if found:
                result = pivot.control(n,base,z)
                check(result['status']=='one','wrong residual rank')
            paths.append((int(not found),len(z),charge+last,z))
    check(len(root)==len(FEATURES) and all(len(f)==len(root) for f in late),'feature shape')
    return dict(root=root,late=late,y=[p[0] for p in paths],cost=[p[1:3] for p in paths]),paths


def bank(m):
    graph = make(m)
    check(key(graph)==m['key'],'input drift')
    path = half(graph)
    if path is None:
        return dict(key=m['key'],film=None,cases=[])
    s,r,l = forms(path)
    cases = []
    for v in range(4):
        _,rows = encode(r,len(s),m['seed']*4+v)
        trial,paths = explore(len(s),rows)
        trial.update(code=digest(dump(rows)),orders=digest(dump(paths)))
        cases.append(trial)
    return dict(key=m['key'],film=digest(dump(path)),cases=cases)

def training(rows):
    import numpy as np
    import disk_tree as router
    data = [r for v in rows for r in v['cases']]
    X,L,Y = [np.array([r[k] for r in data],dtype=np.int64) for k in ('root','late','y')]
    check(len(data)>=48 and len(data)%4==0,'training groups')
    inputs = X,L,Y,None
    return dict(axis=0,static=int(Y.sum(0).argmin()),
                early=router.fit(inputs,2,1,False),adaptive=router.fit(inputs,2,1,True))


def selected(model,row):
    import disk_tree as router
    return model if isinstance(model,int) else router.pick(model,row)


def stats(bank, models):
    check(models.keys()==set(ROUTES),'models')
    results = {}
    groups = [v['cases'] for v in bank]
    total = len(bank)
    cases = [r for g in groups for r in g]
    for name in ROUTES:
        policy = models[name]
        wins = [sum(1-r['y'][selected(policy,r)] for r in g) for g in groups]
        charges = [r['cost'][selected(policy,r)] for r in cases]
        actions = Counter(selected(policy,r) for r in cases)
        results[name] = dict(success=sum(wins),allfour=wins.count(4),
            none=wins.count(0),unstable=sum(0<w<4 for w in wins),
            steps=sum(w[0] for w in charges),probes=sum(w[1] for w in charges),
            maxprobes=max((w[1] for w in charges),default=0),actions=dict(sorted(actions.items())))
    matched = {}
    for name in ROUTES[:-1]:
        pairs = Counter()
        for r in cases:
            a = r['y'][selected(models['adaptive'],r)]
            b = r['y'][selected(models[name],r)]
            pairs['win' if a<b else 'loss' if a>b else 'tie']+=1
        pairs['tie'] += 4*groups.count([])
        matched[name] = pairs
    return dict(graphs=total,encodings=4*total,missing=groups.count([]),
                best_seen=sum(1-min(r['y']) for r in cases),policies=results,paired=matched,
                charged_16=sum(sum(k[1] for k in r['cost']) for r in cases))


def batches(plan, names, jobs):
    items = [m for m in plan['items'] if m['group'] in names]
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        result = []
        for row in pool.map(bank,items,chunksize=1):
            result.append(row)
            if len(result)%24==0:
                print('films',len(result),'of',len(items),flush=True)
    return result


def save_or_test(name,data,write):
    p = BASE/(name+'.json')
    content = dump(data)
    if write:
        with p.open('xb') as f:
            f.write(content)
    check(p.read_bytes()==content,'result drift in '+name)
    print(name,len(content),digest(content),flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['lock','train','test','replay','report'])
    parser.add_argument('--jobs',type=int,default=3)
    args = parser.parse_args()
    check(1<=args.jobs<=8,'workers')
    for k in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
        os.environ[k] = '1'
    if args.mode=='lock':
        save_or_test('disk-plan',lock(),True)
        return
    plan = load('disk-plan')
    check(plan['files']==signatures(),'unfrozen files')
    check(len(plan['items'])==sum(SIZES)==len({m['key'] for m in plan['items']}),'graph ids')
    if args.mode=='replay':
        save_or_test('disk-plan',lock(),False)
    if args.mode in ('train','replay'):
        train = batches(plan,['train'],args.jobs)
        models = training(train)
        info = dict(plan=digest(dump(plan)),training=digest(dump(train)),
                    models=models,train=stats(train,models))
        save_or_test('disk-model',info,args.mode=='train')
        print(info['train'],flush=True)
        if args.mode=='train':
            return
    info = load('disk-model')
    check(info['plan']==digest(dump(plan)),'wrong model')
    if args.mode in ('test','replay'):
        rows = batches(plan,['test','larger'],args.jobs)
        result = dict(model=digest(dump(info)),data=digest(dump(rows)))
        offset = 0
        for name,count in zip(STAGES[1:],SIZES[1:],strict=True):
            group = rows[offset:offset+count]
            result[name] = stats(group,info['models'])
            offset += count
        check(offset==len(rows),'test split')
        result['units'] = [dict(key=v['key'],film=v['film'],
            routes={k:[[selected(m,r),1-r['y'][selected(m,r)],*r['cost'][selected(m,r)]]
                   for r in v['cases']] for k,m in info['models'].items()}) for v in rows]
        save_or_test('disk-test',result,args.mode=='test')
    final = load('disk-test')
    check(final['model']==digest(dump(info)),'mixed results')
    for k in STAGES[1:]:
        print(k,final[k])


if __name__=='__main__':
    main()
