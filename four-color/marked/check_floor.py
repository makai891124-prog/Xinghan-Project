"""Replay finite witnesses to the adaptive budget lower bound, without optimizing trees."""
from __future__ import annotations

from collections import Counter
from itertools import combinations, combinations_with_replacement
import argparse
import json
import os
from pathlib import Path
import subprocess

import fare as R
import faces as F
import hear
import trade
from foam import check
from check_hear import checked

READ = {i:R.fingerprint(i) for i in R.SHEETS}
GROUPS = {v:tuple(i for i in READ if READ[i]==v) for v in sorted(set(READ.values()))}


def dark(edges):
    return {k:v for k,v in GROUPS.items() if all(k[e]=='0' for e in edges)}


def tied(words):
    return any(len(xs)>=3 and any(k!=t and len(ys)>=2 for t,ys in words.items())
               for k,xs in words.items())


def wall(words):
    return any(len(xs)>=2 for xs in words.values()) and all(
        any(k[e]=='0' and len(xs)>=2 for k,xs in words.items()) or
        tied({k:v for k,v in words.items() if k[e]=='1'}) for e in range(12))


def check_inputs():
    check(len(READ)==81 and len(GROUPS)==31 and sum(map(len,GROUPS.values()))==81,'old')
    all_sixes=[xs for xs in GROUPS.values() if len(xs)==6]
    check(len(all_sixes)==4,'six groups')
    for e in range(12):
        check(any(len(xs)==6 for xs in dark([e]).values()),'one')
    pairs=list(combinations_with_replacement(range(12),2))
    check(all(tied(dark(es)) for es in pairs),'two')
    triples=list(combinations_with_replacement(range(12),3))
    check(all(wall(dark(es)) for es in triples),'three')
    difficult=[a for a in triples if not tied(dark(a))]
    print('one, two, three',12,len(pairs),len(triples),'wall only',len(difficult))
    for es in difficult:
        unseen=set(range(6)).difference(*(F.SIDES[e] for e in es))
        check(len(unseen)==2 and len({v//2 for v in unseen})==1,'opposite holes')
    print('example',difficult[0],dark(difficult[0]))
    # All 81 blind spots are represented, so this also checks every effective split.
    probes=R.probes()
    check(len(probes)==81,'questions')
    counts=Counter()
    for p in probes.values():
        by_bits=[[sum(R.read(i,p)==b for i in xs) for xs in all_sixes] for b in (0,1)]
        for select in combinations(range(4),3):
            n=max(sum(arr[i]>=3 for i in select) for arr in by_bits)
            check(n>=2,'three such groups')
            counts[n]+=1
    print('majorities on same side',dict(sorted(counts.items())))


def feasible(questions,dots):
    return (questions>=12 and dots>=24) or (questions>=13 and dots>=23)


def bounds():
    profiles=[Counter(),Counter()]
    for n in range(243):
        d=R.L.fill(R.L.back(n))
        def lamp(p):
            return checked(R.CUBE,d,p)
        r,a=hear.small(lamp)
        b=trade.hear(lamp)
        check(r==trade.recover(b)==R.L.back(n),'two policies')
        for t,path in enumerate((a,b)):
            profiles[t][len(path),sum(sum(p) for q,p,k in path)]+=1
    maxima=[tuple(max(row[i] for row in c) for i in (0,1)) for c in profiles]
    check(maxima==[(12,24),(13,23)],'budget')
    for v,c in zip(maxima,profiles):
        print('maxima',v,'memories realizing both',c[v])
    return [[int(feasible(q,d)) for d in range(27)] for q in range(17)]


def lean(grid):
    folder=Path(__file__).resolve().parents[1]/'Lean'
    src="""import FifteenFloorReal
open Xinghan.Marked Xinghan.Marked.Listen Xinghan.Marked.Listen.Hear
open Xinghan.Marked.Listen.Hear.Tree Xinghan.Marked.Listen.Hear.Floor
def ok (n m : Nat) := decide ((12≤n ∧ 24≤m) ∨ (13≤n ∧ 23≤m))
example (n m : Nat) : ok n m=true ↔ ∃ s : Physical, Meets s n m := by
  rw [frontier,ok,decide_eq_true_eq]
#eval (List.range 17).map fun n => (List.range 27).map fun m => (ok n m).toNat
"""
    out=subprocess.run(['lean','-j','2','--stdin'],input=src,cwd=folder,encoding='utf8',
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
        env=dict(os.environ,LEAN_PATH=str(folder/'.lake'/'build'/'lib'/'lean')))
    check(out.returncode==0,out.stdout[:700])
    check(grid==json.loads(out.stdout),'printed bounds')
    print('Lean statement and 459 sample budgets')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lean',action='store_true')
    args=ap.parse_args()
    check_inputs()
    grid=bounds()
    if args.lean:lean(grid)
    print('PASS simultaneous budgets')
