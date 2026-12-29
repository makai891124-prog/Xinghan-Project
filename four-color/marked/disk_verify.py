"""Run each frozen policy directly, then compare to disk-test and check certificates.

The action function sees only the current state and a frozen policy. It does not
build the 16-way panel. Run from the directory containing this script.
"""
from __future__ import annotations
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
import os

from certificates import run
from challenge import key
from cut_study import half
from disk_trial import (make, encode, WIDTH, ROUTES, probe, load, digest, dump, BASE,
                        signatures, save_or_test)
from foam import check, forms
from moments import movie
import pivot
from pivot_cert import source


def choose(node, features):
    while type(node) is list:
        k,t,left,right = node
        node = left if features[k]<=t else right
    check(type(node) is int and 0<=node<WIDTH,'bad choice')
    return node


def act(n,rows,policy):
    """No trial continuation, not even for determining the late action."""
    live = (1<<n)-1
    path = []
    probes = 0
    early = late = limit = None
    while True:
        x,opts,k = probe(rows,live)
        x = [*x,len(path)]
        if early is None:
            limit = max(1,(x[2]+1)//2)
            early = policy//WIDTH if type(policy) is int else choose(policy['early'],x)
        if late is None and (len(path)>=limit or not opts):
            late = policy%WIDTH if type(policy) is int else choose(policy['late'][early],x)
        probes += k
        if not opts:
            break
        i,rows = opts[early if late is None else late]
        check((live>>i)&1,'repeated disk')
        live ^= 1<<i
        path.append(i)
    return [early*WIDTH+late,int(x[2]==0),len(path),probes],tuple(path)


def one(args):
    meta,policies = args
    g = make(meta)
    check(key(g)==meta['key'],'wrong graph')
    film = half(g)
    routes = {k:[] for k in ROUTES}
    raw = dict(film=None if film is None else digest(dump(film)),key=meta['key'],routes=routes)
    proofs = {}
    refs = {k:[] for k in ROUTES}
    if film is not None:
        seeds,rows,_ = forms(film)
        n = len(seeds)
        mov = movie(g,film)
        check(mov.seeds==n and tuple(rows)==mov.factors[n:],'reduction trace')
        for j in range(4):
            perm,r = encode(rows,n,meta['seed']*4+j)
            back = sorted(range(n),key=perm.__getitem__)
            check([perm[i] for i in back]==list(range(n)),'disk permutation')
            for name in ROUTES:
                score,path = act(n,r,policies[name])
                routes[name].append(score)
                if name=='axis':
                    old = pivot.propose(n,r)
                    trace = old['partial'] if 'partial' in old else [i for i,_ in old['trace']]
                    check((old['status']=='one')==bool(score[1]) and tuple(trace)==path,
                          'axis and pivot.propose differ')
                if not score[1]:
                    refs[name].append(None)
                    continue
                chosen = pivot.control(n,r,path)
                check(chosen['status']=='one','proposal')
                d = tuple(chosen['dots'][i] for i in perm)
                t = tuple(back[i] for i in path)
                check(pivot.control(n,rows,t,d)['status']=='one','unpermuted table')
                if d not in proofs:
                    proofs[d] = (len(proofs),source(g,film,d,t),t)
                refs[name].append(proofs[d][0])
    certs = [dict(dots=''.join(map(str,d)),order=t,sha256=digest(src.encode()))
             for d,(_,src,t) in proofs.items()]
    return raw,dict(refs=refs,certs=certs),[src for _,src,_ in proofs.values()]


def summaries(units):
    out = {}
    for k in ROUTES:
        sets = [u['refs'][k] for u in units]
        counts = Counter(len(set(t)-{None}) for t in sets)
        out[k] = dict(by_tables=[counts[j] for j in range(5)],
                      same4=sum(len(t)==4 and None not in t and len(set(t))==1 for t in sets),
                      success=sum(sum(i is not None for i in t) for t in sets))
    return out


def proof(job):
    name,src = job
    log = run(src)
    check('Witness.certificate' in log,'expected certificate')
    return name


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs',type=int,default=2)
    ap.add_argument('--lean',action='store_true')
    ap.add_argument('--write',action='store_true')
    ap.add_argument('--only',type=int,help='limit Lean checks to graph 1..192')
    args = ap.parse_args()
    check(1<=args.jobs<=8,'worker range')
    check(args.only is None or (args.lean and 1<=args.only<=192),'graph range')
    plan = load('disk-plan')
    model = load('disk-model')
    check(plan['files']==signatures() and model['plan']==digest(dump(plan)),'frozen data')
    meta = [m for m in plan['items'] if m['group']!='train']
    check([m['group'] for m in meta]==['test']*96+['larger']*96,'two panels')
    # Complete all policy runs before reading any test outcome.
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        trials = list(pool.map(one,((m,model['models']) for m in meta)))
    final = load('disk-test')
    check(final['model']==digest(dump(model)),'wrong model')
    check(final['units']==[r for r,_,_ in trials],'solo policy results')
    units = [u for _,u,_ in trials]
    record = dict(test=digest((BASE/'disk-test.json').read_bytes()),units=units)
    for name,group in [('test',units[:96]),('larger',units[96:])]:
        s = summaries(group)
        check(all(s[k]['success']==final[name]['policies'][k]['success']
                  for k in ROUTES),'success totals')
        record[name] = dict(distinct=sum(len(u['certs']) for u in group),policies=s)
        print(name,record[name],flush=True)
    save_or_test('disk-proof',record,args.write)
    tasks = [(f'{i}.{j}',src) for i,(_,_,srcs) in enumerate(trials,1)
             if args.only is None or i==args.only for j,src in enumerate(srcs)]
    print('PASS',len(units),'solo routes for all four policies and encodings,',
          len(tasks),'distinct graph and marking inputs selected',flush=True)
    if args.lean:
        os.environ['LEAN_NUM_THREADS'] = '2'
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for i,status in enumerate(pool.map(proof,tasks),1):
                if i%20==0 or i==len(tasks):
                    print('PASS Lean',i,'of',len(tasks),status,flush=True)


if __name__=='__main__':
    main()
