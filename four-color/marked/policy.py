"""An offline, size-separated pilot. No model weights, remote service or coloring.

Four policies share the same limit on full paths, not equal wall time or total
work. A fitted policy uses a tiny table of smoothed success frequencies.
Use 'train', then 'test', then 'check' in an empty output directory.
"""
from __future__ import annotations
import argparse, hashlib, json, time
from collections import Counter, defaultdict
from pathlib import Path
from random import Random
from foam import Certificate, check, faces, forms, reductions
from sparse import audit, small
from spheres import belts, dual, flipped, relabel, subdivide, truncate

METHODS = ('order', 'random', 'geometry', 'table')
TRIALS = 4
LIMIT = 30000
SOURCES = ('policy.py','spheres.py','foam.py','sparse.py')


def trainset():
    for i in range(36):
        n,k = ((4,2),(5,2),(6,2),(4,3),(5,3),(7,2))[i%6]
        t = belts(n,k)
        yield f'train-{i}',dual(flipped(t, 2+i//3, 92155+i, 4))


def evaluations():
    for n,k in [(5,4),(5,5),(5,6),(5,7),(6,4),(6,5),(6,6),(7,3),(7,4),(7,5),(8,3),(8,4)]:
        yield f'rings-{n}-{k}', dual(belts(n,k))
    for i,(n,k) in enumerate([(5,4),(6,4),(7,4),(8,3),(8,4),(9,3)]*3):
        yield f'exchange-{i}',dual(flipped(belts(n,k),4+i,7817+i,4))
    for n,k in [(4,2),(5,2),(6,2)]:
        yield f'truncate-{n}-{k}',truncate(belts(n,k))
    for n,k in [(5,1),(4,2),(5,2)]:
        yield f'midpoint-{n}-{k}',dual(subdivide(belts(n,k)))


def canonical(vs):
    """Root a dart, traverse vertices in cyclic order, rename edges at first sight.
    Minimize over all darts and both simultaneous orientations.
    """
    at=defaultdict(list)
    for i,t in enumerate(vs):
        for e in t:
            at[e].append(i)
    def word(i, e, parity):
        pending,seen,track,keys = [(i,e)],set(),[],{}
        for h,k in pending:
            if h in seen:
                continue
            seen.add(h)
            start=vs[h].index(k)
            for j in range(3):
                x=vs[h][(start+parity*j)%3]
                track.append(keys.setdefault(x,len(keys)))
                a,b=at[x]
                pending.append((a+b-h,x))
        check(len(seen)==len(vs),'connected inputs only')
        return tuple(track)
    pick=min(word(i,e,k) for i,t in enumerate(vs) for e in t for k in [1,-1])
    return hashlib.sha256(bytes(pick)).hexdigest()


def signatures():
    base=Path(__file__).resolve().parent
    return {k:hashlib.sha256((base/k).read_bytes()).hexdigest() for k in SOURCES}


def describe(vs):
    rings=faces(vs)
    sides=defaultdict(list)
    corner={}
    for f in rings:
        for i,e in enumerate(f):
            sides[e].append(len(f))
            corner[tuple(sorted((e,f[i-1])))] = len(f)
    def key(m):
        _,e,a,d,b,c=m
        return (*sorted(min(k,8) for k in sides[e]),
                *sorted(min(corner[tuple(sorted(t))],8) for t in ((a,b),(c,d))))
    return key


def trail(vs, method, seed, table=None):
    rng=Random(seed)
    path,features=[],[]
    while vs:
        candidates=list(reductions(vs))
        forced=[p for p in candidates if p[0][0]=='tri']
        if not forced:
            forced=[p for p in candidates if p[0][2]==p[0][3] or p[0][4]==p[0][5]]
        if forced:
            candidates=forced
        else:
            key=describe(vs)
            if method in ('random','train'):
                rng.shuffle(candidates)
            elif method=='geometry':
                # Prefer adjacent small faces, then large faces opposite the rung.
                candidates.sort(key=lambda p:(key(p[0])[:2],-sum(key(p[0])[2:])))
            elif method=='table':
                candidates.sort(key=lambda p:-table.get(str(key(p[0])),0.5))
        for m,rest in candidates:
            try:
                faces(rest)
            except ValueError:
                continue
            if not forced:
                features.append(str(key(m)))
            vs=rest
            path.append(m)
            break
        else:
            return dict(status='blocked',steps=path,features=features)
    seeds,fs,_=forms(path)
    try:
        d=small(fs,len(seeds),term_limit=LIMIT)
    except OverflowError:
        return dict(status='budget',steps=path,features=features)
    return dict(status='zero' if d is None else 'hit',steps=path,dots=d,features=features)


def choose(vs, method, i, r, table):
    # Same external input for each policy and the same transformation per attempt.
    g=relabel(vs, 20001+i*10+r, bool(r%2))
    return g,trail(g,method,50001+10*i+r,table)


def train():
    before=time.perf_counter()
    c=defaultdict(lambda:[0,0])
    good,total=0,0
    examples={}
    for i,(name,vs) in enumerate(trainset()):
        examples[name]=canonical(vs)
        for r in range(6):
            g,t=choose(vs,'train',i+99,r,None)
            win=int(t['status']=='hit')
            if win:
                audit(g,Certificate(t['steps'],t['dots']))
            good+=win
            total+=1
            for z in t['features']:
                c[z][0]+=win
                c[z][1]+=1
    table={k:(p+2)/(n+4) for k,(p,n) in c.items()}
    return dict(rollouts=total,hits=good,training_seconds=time.perf_counter()-before,
                train=examples,sources=signatures(),counts=c,table=table)


def test(fit):
    check(fit['sources']==signatures(),'source mismatch')
    out=dict(locked=fit['sources'],trials=TRIALS,limit=LIMIT,examples=[])
    seen=set(fit['train'].values())
    for i,(name,vs) in enumerate(evaluations()):
        check(len(vs)>30, 'must be larger than every training input')
        key=canonical(vs)
        if key in seen:
            print('duplicate, excluded',name)
            continue
        seen.add(key)
        row=dict(tag=name,vertices=len(vs),key=key,paths={})
        for method in METHODS:
            paths=[]
            for j in range(TRIALS):
                begin=time.perf_counter()
                g,t=choose(vs,method,i,j,fit['table'])
                t['seconds']=time.perf_counter()-begin
                if t['status']=='hit':
                    t['audit']=audit(g,Certificate(t['steps'],t['dots']))
                del t['features']
                paths.append(t)
            row['paths'][method]=paths
        print(name,*[''.join(t['status'][0] for t in row['paths'][m]) for m in METHODS],flush=True)
        out['examples'].append(row)
    return out


def summarize(r):
    answer={}
    for method in METHODS:
        sets=[e['paths'][method] for e in r['examples']]
        calls=[p for s in sets for p in s]
        answer[method]=dict(first=sum(s[0]['status']=='hit' for s in sets),
            any=sum(any(p['status']=='hit' for p in s) for s in sets),counts=dict(Counter(t['status'] for t in calls)),
            median_path_steps=sorted(len(t['steps']) for t in calls)[len(calls)//2],
            seconds=round(sum(t['seconds'] for t in calls),4))
    return answer


def recheck(fit, testdata):
    check(fit['sources']==testdata['locked']==signatures(),'source mismatch')
    n=0
    records=iter(testdata['examples'])
    seen=set(fit['train'].values())
    for i,(name,vs) in enumerate(evaluations()):
        key=canonical(vs)
        if key in seen:
            continue
        seen.add(key)
        row=next(records)
        check(row['key']==key and row['tag']==name and row['vertices']==len(vs),'inputs')
        for m in METHODS:
            check(len(row['paths'][m])==TRIALS,'missing attempt')
            for j,t in enumerate(row['paths'][m]):
                g,u=choose(vs,m,i,j,fit['table'])
                for field in ['status','steps','dots']:
                    check(json.loads(json.dumps(u.get(field)))==t.get(field),'trace mismatch')
                if t['status']=='hit':
                    cert=Certificate(tuple(map(tuple,t['steps'])),tuple(t['dots']))
                    check(audit(g,cert)==t['audit'],'certificate replay')
                    n+=1
    check(next(records,None) is None,'unexpected example')
    print('PASS',len(testdata['examples']),'held-out inputs,',n,'accepted certificates')


def save(p,x):
    Path(p).write_text(json.dumps(x,ensure_ascii=False,separators=(',',':'),allow_nan=False),encoding='utf8')


if __name__=='__main__':
    q=argparse.ArgumentParser()
    q.add_argument('command',choices=['train','test','check'])
    q.add_argument('path',type=Path)
    a=q.parse_args()
    a.path.mkdir(exist_ok=True,parents=True)
    f=a.path/'fit.json'
    r=a.path/'trials.json'
    if a.command=='train':
        data=train()
        save(f,data)
        print('training',data['hits'],data['rollouts'],len(data['table']),data['training_seconds'])
    else:
        fit=json.loads(f.read_text(encoding='utf8'))
        if a.command=='test':
            result=test(fit)
            save(r,result)
        else:
            result=json.loads(r.read_text(encoding='utf8'))
            recheck(fit,result)
        print(json.dumps(summarize(result),indent=2))
