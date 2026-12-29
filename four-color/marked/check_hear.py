"""Independent replay of adaptive probes on the actual shared-edge cube."""
from __future__ import annotations
import argparse
from collections import Counter
import itertools as it
import json
import os
from pathlib import Path
import subprocess

import hear as H
import listen as L
from check_probe import tait
from check_triple import raw
from foam import check
from probe import Return


def checked(cube,d,p):
    value=raw(cube,p[:3]+tuple((x+y)%3 for x,y in zip(d,p[3:])))
    check(value in (0,1),'full reading')
    return value


def certificate(path):
    return [[L.rank(q),sum(d),v,*d] for q,d,v in path]


def replay(full):
    cube=tuple(tait(Return((L.PORTS,)+L.WEB)))
    check(len(cube)==24,'complete graph')
    words=[]
    for name,choose,realize in [('five edges',H.identify,H.five_edge),
                                ('three differences',H.identify,H.compact),
                                ('reorder',H.small,H.compact)]:
        depth=Counter()
        costs=Counter()
        results={}
        leaves=set()
        book={}
        for i in range(243):
            x=L.back(i)
            d=L.fill(x)
            check(H.target(realize(x))==x,'realization')
            state,path=choose(lambda p:checked(cube,d,p),realize)
            check(state==x,'identifier')
            depth[len(path)]+=1
            costs[sum(sum(d)for q,d,v in path)]+=1
            key=tuple(v for q,t,v in path)
            check(key not in leaves,'duplicated transcript')
            leaves.add(key)
            for n,(_,t,v) in enumerate(path):
                check(t==book.setdefault(key[:n],t),'chooser uses hidden state')
            results[x]=path
        for q in leaves:
            check(not any(q[:i] in leaves for i in range(len(q))),'prefix')
        check(dict(depth)=={8:67,10:67,11:14,12:95},'depth ledger')
        if name!='three differences':
            words.append([certificate(results[L.back(i)]) for i in range(243)])
        limit={'five edges':49,'three differences':33,'reorder':24}[name]
        check(max(costs)==limit,'fee ceiling')
        print(name,'worst',max(depth),max(costs),'calls',sum(k*v for k,v in depth.items()),
              'total added dots',sum(k*v for k,v in costs.items()),'costs',dict(sorted(costs.items())))
    if full:
        total=0
        for d in it.product(range(3),repeat=9):
            y,path=H.small(lambda p:checked(cube,d,p))
            check(path==results[L.save(d)] and y==L.save(d),'original graph')
            total+=len(path)
        print('all 19683 tables, raw calls',total)
    return words


def intersections(full):
    states=[(0,)+x for x in it.product(range(3),repeat=4)]
    darkness={q:{x for x in states if not H.projected(x,q)} for q in states}
    check(all(len(v)==41 for v in darkness.values()),'single test')
    counts=Counter()
    for a,b in it.product(states,repeat=2):
        d=sum(i!=j for i,j in zip(a,b))
        size=len(darkness[a]&darkness[b])
        check(4*size==83+3**(4-d)*(-1)**d,'overlap')
        counts[d,size]+=1
    print('same charge, all ordered pairs',dict(sorted(counts.items())))
    if full:
        c=Counter(len(darkness[a]&darkness[b]&darkness[t])
                  for a,b,t in it.combinations(states,3))
        print('triple overlap, no repeated tests',dict(sorted(c.items())))


def lean(expected):
    folder=Path(__file__).resolve().parents[1]/'Lean'
    src="""import FifteenHearPrice
open Xinghan.Marked Xinghan.Marked.Listen Xinghan.Marked.Listen.Hear
open Xinghan.Marked.Listen.Hear.Tree
def walk (x : State) : Physical → List (List Nat)
  | .stop => []
  | .fork p k =>
    let q := shape p
    let v := lamp q x
    ([rank q,fee p,v.toNat]++allWires.map (fun e => dots (assign p e)))::walk x (k v)
#eval [real,realLow].map fun tree => (List.range 243).map fun n => walk (back n) tree
"""
    out=subprocess.run(['lean','-j','2','--stdin'],input=src,cwd=folder,encoding='utf8',
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
        env=dict(os.environ,LEAN_PATH=str(folder/'.lake'/'build'/'lib'/'lean')))
    check(out.returncode==0,out.stdout[:750])
    check(json.loads(out.stdout)==expected,'Lean transcripts')
    print('both Lean trees checked, including all wires, query, fee, answer and branch order')


def negatives():
    for f in (H.small,H.identify):
        for oracle in (lambda p:0,lambda p:2,lambda p:'1'):
            try:f(oracle)
            except ValueError:pass
            else:raise AssertionError('bad read')
        try:f(lambda p:0,lambda q:(0,)*12)
        except ValueError:pass
        else:raise AssertionError('bad query')


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--full',action='store_true')
    cli.add_argument('--lean',action='store_true')
    args=cli.parse_args()
    negatives()
    words=replay(args.full)
    intersections(args.full)
    if args.lean:lean(words)
    print('PASS adaptive recognition and branch budgets')
