"""Separate locked stress panel. One geometric trail per input, before any tuning.

Inputs are deterministic constructions. No claim of uniform sampling.
Mark search limit = 128 distinct nonterminal states. At most two axes move.
The one-coordinate and two-coordinate methods each get this cap independently.
"""
from __future__ import annotations
import hashlib
import json
from pathlib import Path
from collections import Counter,defaultdict
from foam import faces, forms, check, indices
from spheres import belts, flipped, truncate, subdivide, relabel, dual, oriented
from policy import trail
from directions import search,validate

BASE = Path(__file__).parent
FILES = ('spheres.py','policy.py','foam.py','sparse.py','sweep.py','directions.py','challenge.py')


def thirds(ts):
    """Divide each old triangular face into nine triangles respecting orientation."""
    arcs=oriented(ts)
    n=1+max(i for i,_ in arcs)
    e={v:n+k for k,v in enumerate(sorted(arcs))}
    out=[]
    for i,(a,b,c) in enumerate(ts):
        m=n+len(e)+i
        for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
            out.extend(((x,e[x,y],e[x,z]),(e[x,y],m,e[x,z]),(e[x,y],e[y,x],m)))
    check(len(out)==9*len(ts),'subdivision')
    oriented(out)
    return tuple(out)


def inputs():
    for k in range(9,17):
        yield 'tube-'+str(k),dual(belts(5,k))
    for i in range(8):
        t=flipped(belts(5+i%4,9+i//4),50+i*11,5100+i,5)
        yield 'irregular-'+str(i),dual(t)
    for n in range(5,9):
        for k in (3,4):
            yield f'cut-{n}-{k}',truncate(belts(n,k))
    for n,k in ((5,3),(6,3),(7,2),(7,3),(8,2),(8,3)):
        yield f'halves-{n}-{k}',dual(subdivide(belts(n,k)))
    for n in range(5,9):
        yield f'thirds-{n}',dual(thirds(belts(n,2)))
    yield 'cut-halves',truncate(subdivide(belts(5,2)))
    yield 'quarters',dual(subdivide(subdivide(belts(5,2))))


def key(vs):
    # Same dart normalization as policy.canonical, with two-byte edge names.
    at=defaultdict(list)
    for i,t in enumerate(vs):
        for e in t:
            at[e].append(i)
    def word(i,e,sign):
        q,seen,r,d = [(i,e)],set(),[],{}
        for j,a in q:
            if j in seen:
                continue
            seen.add(j)
            p=vs[j].index(a)
            for k in range(3):
                x=vs[j][(p+k*sign)%3]
                r.append(d.setdefault(x,len(d)))
                b,c=at[x]
                q.append((b+c-j,x))
        check(len(seen)==len(vs),'connected')
        return r
    best=min(word(i,e,z) for i,t in enumerate(vs) for e in t for z in [1,-1])
    return hashlib.sha256(b''.join(r.to_bytes(2,'big') for r in best)).hexdigest()


def locked():
    items=[]
    for i,(name,vs) in enumerate(inputs()):
        f=faces(vs)
        items.append(dict(tag=name,vertices=len(vs),key=key(vs),minface=min(map(len,f)),
                          seed=311000+i,mirror=bool(i%2)))
    return dict(sources={p:hashlib.sha256((BASE/p).read_bytes()).hexdigest() for p in FILES},
                items=items)


def inverse_value(form, x):
    y=0
    for i in indices(form):
        y ^= x[i]
    return y


def lift(n,fs,result):
    """Recover an explicit assignment by trying at most four values per step."""
    from directions import with_disks, project
    rows = with_disks(n,fs)+tuple(1<<i for i,d in enumerate(result['dots']) for _ in range(d))
    history=[]
    for v in result['route']:
        history.append((v,rows))
        rows=project(rows,v)
        check(rows is not None,'bad replay')
    check(not rows,'final rows')
    x=[0]*n
    for v,rows in reversed(history):
        for t in range(4):
            y=[a ^ (t if v>>i&1 else 0) for i,a in enumerate(x)]
            if all(inverse_value(f,y) for f in rows):
                x=y
                break
        else:
            raise ValueError('no lift')
    return x


def verify(vs,film,sol):
    disks,fs,labels=forms(film)
    hits=validate(len(disks),fs,sol['dots'],sol['route'])
    check(hits==sol['hits'],'hit data')
    assignment=lift(len(disks),fs,sol)
    values={e:inverse_value(form,assignment) for e,form in labels.items()}
    check(set(values)=={e for t in vs for e in t}, 'edges')
    check(all({values[e] for e in t}=={1,2,3} for t in vs),'not Tait')
    return assignment


def run(plan):
    results=[]
    for (name,vs),r in zip(inputs(),plan['items'],strict=True):
        check(name==r['tag'],'name')
        g=relabel(vs,r['seed'],r['mirror'])
        p=trail(g,'geometry',0)
        film=p['steps']
        result=dict(tag=name,baseline=p['status'],steps=film)
        if p['status']!='blocked':
            seeds,fs,_=forms(film)
            result.update(n=len(seeds),z=len(fs))
            for width,method in [(1,'axes'),(2,'pairs')]:
                sol,count,cut=search(len(seeds),fs,width=width,limit=128)
                status='hit' if sol else ('budget' if cut else 'unknown')
                if sol:
                    sol['assignment']=verify(g,film,sol)
                result[method]=dict(states=count,status=status,solution=sol)
        print(name,r['vertices'],p['status'],*(result.get(k,{}).get('status','-') for k in ('axes','pairs')),flush=True)
        results.append(result)
    for k in ('baseline','axes','pairs'):
        print(k,Counter(x[k] if k=='baseline' else x.get(k,{}).get('status','blocked') for x in results))
    return dict(items=results)


if __name__=='__main__':
    import argparse
    cfg=argparse.ArgumentParser()
    cfg.add_argument('stage',choices=['lock','test','replay'])
    stage=cfg.parse_args().stage
    def dump(x):
        return (json.dumps(x,separators=(',',':'))+'\n').encode()
    plan=locked()
    checks=BASE/'checks'
    freeze=checks/'challenge-plan.json'
    data=checks/'challenge.json'
    print('plan',hashlib.sha256(dump(plan)).hexdigest(),len(plan['items']),'inputs',
          len({v['key'] for v in plan['items']}),'distinct',flush=True)
    if stage=='lock':
        with freeze.open('xb') as f:
            f.write(dump(plan))
    else:
        check(dump(plan)==freeze.read_bytes(),'plan changed')
        results=run(plan)
        if stage=='test':
            with data.open('xb') as f:
                f.write(dump(results))
        else:
            check(data.read_bytes()==dump(results),'replay mismatch')
            print('PASS challenge')
