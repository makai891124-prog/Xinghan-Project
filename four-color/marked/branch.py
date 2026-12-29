"""Minimum nonzero GF(4) dot reading from uncolored incident triples.

Two schedules. The default fuses a gate with its outgoing sums, eliminating
rows only at vertex cuts. --fine keeps the exact column order, intermediate
cuts and tie rule of the Lean reference in the supplied vertex order.
No matching, embedding, legal coloring, floating point values or truncation.
"""
from __future__ import annotations
import argparse
import json
from collections import Counter
from dataclasses import dataclass
from itertools import product
from pathlib import Path

from foam import check
from needle import evaluate, schedule, step, MUL, LOCAL

INV = (0,1,3,2)
THREE = (0,1,2)


@dataclass(slots=True)
class PathNode:
    previous: PathNode | None
    dots: tuple


@dataclass(slots=True)
class Card:
    path: PathNode | None
    cost: int
    row: dict


def add_multiple(target,base,ratio):
    mul=MUL[ratio]
    for k,v in base.items():
        t=target.get(k,0)^mul[v]
        if t:target[k]=t
        else:target.pop(k,None)


def keep(items):
    """Use the earliest live column, then the cheapest pivot.

    Missing entries are zero. The sorted union suffices because elimination
    cannot create a new nonzero outside that union. Echelon rows are scratch
    space only. The returned cards always hold the original rows.
    """
    work=[(item,dict(item.row)) for item in items if item.row]
    columns=sorted({key for _,row in work for key in row})
    kept=[]
    for k in columns:
        live=[(item,r) for item,r in work if k in r]
        if not live:continue
        item,z=min(live,key=lambda t:t[0].cost)
        kept.append(item)
        inv=INV[z[k]]
        for _,r in live:
            if r is not z:add_multiple(r,z,MUL[inv][r[k]])
        z.clear()
        work=[(w,r) for w,r in work if r]
        if not work:break
    check(not work,'residual row')
    return kept


def narrow(stars):
    """Greedy layout by number of neighbors' legs already on the cut."""
    ends={}
    for i,t in enumerate(stars):
        for e in t:ends.setdefault(e,[]).append(i)
    near=[[a+b-i for e in t for a,b in (ends[e],)] for i,t in enumerate(stars)]
    remaining=set(range(len(stars)))
    active={}
    out=[]
    first=0
    while remaining:
        if not active:
            while first not in remaining:first+=1
            v=first
        else:
            # Close as many legs as possible. Then prefer an active neighbor,
            # keeping insertion order for ties (do not just follow vertex IDs).
            v=min(active,key=lambda j:(-active[j],-sum(active.get(w,0) for w in near[j])))
        remaining.remove(v)
        active.pop(v,None)
        t=stars[v]
        out.append(t)
        for w in near[v]:
            if w in remaining:active[w]=active.get(w,0)+1
    return tuple(out)


def remembered(path,edges,values):
    new=tuple((e,x) for e,x in zip(edges,values) if x)
    return PathNode(path,new) if new else path


def unpack(path,m):
    t=[0]*m
    while path is not None:
        for e,x in path.dots:
            check(t[e]==0,'duplicate choice')
            t[e]=x
        path=path.previous
    return tuple(t)


def fused(cut,rows,fixed):
    es=cut[2]
    configs=list(product(*[(fixed[e],) if e in fixed else THREE for e in es]))
    for w in rows:
        for dots in configs:
            z=step(cut,w.row,dict(zip(es,dots)))
            yield Card(remembered(w.path,es,dots),w.cost+sum(dots),z)


def open_gate(t,s,rows):
    future=tuple(e for e in t if e not in s)
    r=future+s
    where=[r.index(e) for e in t]
    legal={}
    for u in LOCAL:
        k=tuple(u[t.index(e)] for e in t if e in s)
        legal.setdefault(k,[]).append(tuple(u[t.index(e)] for e in future))
    src=[i-len(future) for i in where if i>=len(future)]
    for w in rows:
        z={}
        for y,a in w.row.items():
            for v in legal.get(tuple(y[i] for i in src),()):z[v+y]=a
        yield Card(w.path,w.cost,z)


def read_leg(e,s,rows,fixed):
    j=s.index(e)
    for w in rows:
        for d in ((fixed[e],) if e in fixed else THREE):
            z={}
            for v,a in w.row.items():
                k=v[:j]+v[j+1:]
                z[k]=z.get(k,0)^MUL[1+(d*v[j])%3][a]
            yield Card(remembered(w.path,(e,),(d,)),w.cost+d,{k:v for k,v in z.items() if v})


def solve(stars,*,fine=False,reorder=False,fixed=None,observer=None):
    """Accept an optional dict of preset dot counts. No preassigned colors."""
    stars=tuple(tuple(v) for v in stars)
    counts=Counter(e for t in stars for e in t)
    m=len(counts)
    check(all(len(v)==3 for v in stars),'triads')
    check(all(type(e) is int and counts[e]==2 for e in counts)
          and set(counts)==set(range(m)),'edge names')
    fixed={} if fixed is None else dict(fixed)
    check(all(type(e) is int and e in counts and type(d) is int and d in THREE
              for e,d in fixed.items()),'presets')
    if reorder:stars=narrow(stars)
    stats=[]
    def reduce(i,op,cut,items):
        batch=list(items)
        kept=keep(batch)
        check(len(kept)<=3**len(cut),'width')
        stats.append(dict(vertex=i,op=op,width=len(cut),tried=len(batch),
                          nonzero=sum(bool(w.row) for w in batch),kept=len(kept)))
        if observer:observer(i,op,cut,batch,kept)
        return kept
    rows=[Card(None,0,{():1})]
    if any(len(set(t))<3 for t in stars):
        rows=[]
    else:
        s=()
        for i,cut in enumerate(schedule(stars)):
            if not rows:break
            if fine:
                future=tuple(e for e in stars[i] if e not in s)
                r=future+s
                rows=reduce(i,'gate',r,open_gate(stars[i],s,rows))
                s=r
                for e in cut[2]:
                    r=tuple(x for x in s if x!=e)
                    rows=reduce(i,e,r,read_leg(e,s,rows,fixed))
                    s=r
            else:rows=reduce(i,'fused',cut[1],fused(cut,rows,fixed))
    check(len(rows)<=1,'final rank')
    d=None
    if rows:
        w=rows[0]
        d=unpack(w.path,m)
        check(w.row=={():1} and sum(d)==w.cost and evaluate(stars,d)==1,'witness')
        check(all(d[e]==x for e,x in fixed.items()),'changed preset')
    return dict(cost=None if d is None else sum(d),dots=d,
                vertices=len(stars),edges=m,width=max((x['width'] for x in stats),default=0),
                peak=max((x['kept'] for x in stats),default=int(bool(rows))),
                tried=sum(x['tried'] for x in stats),trace=stats)


def diamonds(n):
    """Ring of n copies of K4 minus an edge. Endpoints join into one cycle."""
    check(type(n) is int and n>0,'positive number of diamonds')
    s=[]
    for i in range(n):
        a,b,c,d,e,x=range(6*i,6*i+6)
        s.extend(((a,b,(6*i-1)%(6*n)),(a,c,e),(b,d,e),(c,d,x)))
    return tuple(s)


def main():
    from examples import cases
    from mirror import sample
    parser=argparse.ArgumentParser(description=__doc__)
    g=parser.add_mutually_exclusive_group()
    g.add_argument('--case',default='cube')
    g.add_argument('--file',type=Path,help='JSON array of triples of edge IDs starting at 0')
    g.add_argument('--prism',type=int,help='two parallel rings of this length')
    g.add_argument('--diamonds',type=int,help='ring of K4 fragments')
    parser.add_argument('--given-order',action='store_true',help='keep the input layout')
    parser.add_argument('--fine',action='store_true',help='prune separately after each gate and leg')
    parser.add_argument('--trace',action='store_true')
    args=parser.parse_args()
    if args.file:stars=json.loads(args.file.read_bytes())
    elif args.prism is not None:stars=sample(args.prism)[0]
    elif args.diamonds is not None:stars=diamonds(args.diamonds)
    else:
        graph=cases()[args.case]
        check(not graph.circles,'closed vertex-free circles are outside this input')
        stars=graph.stars
    result=solve(stars,fine=args.fine,reorder=not args.given_order)
    if not args.trace:result.pop('trace')
    print(json.dumps(result,separators=(',',':')))


if __name__=='__main__':main()
