"""Cross-check both decision policies on fresh copies of the same graph."""
from __future__ import annotations
import argparse
import os
import json
import subprocess
from pathlib import Path
from collections import Counter
import itertools
from check_hear import checked, certificate
from check_probe import tait
from probe import Return
from foam import check
import trade as T
import hear as H
import listen as L


def full_run(full):
    cube=tuple(tait(Return((L.PORTS,)+L.WEB)))
    check(len(cube)==24,'vertices')
    seen={}
    words={}
    costs=Counter()
    changes=Counter()
    calls=dots=0
    for i in range(243):
        x=L.back(i)
        d=L.fill(x)
        path=T.hear(lambda p:checked(cube,d,p))
        answers=tuple(v for q,p,v in path)
        for j,(q,p,v) in enumerate(path):
            check(seen.setdefault(answers[:j],p)==p,'state leaked into question')
        check(T.recover(path)==x,'decode')
        check(answers not in words,'overlap')
        words[answers]=path
        price=sum(sum(p)for q,p,v in path)
        costs[len(path),price]+=1
        _,old=H.economical(d)
        changes[len(path)-len(old),price-sum(sum(p) for q,p,v in old)]+=1
        calls+=len(path)
        dots+=price
    check(not any(q[:i]in words for q in words for i in range(len(q))),'short code')
    check(costs=={(8,21):67,(10,23):67,(12,21):45,(12,22):27,(10,22):14,
        (13,23):14,(12,23):9},'price distribution')
    print('length, price',dict(sorted(costs.items())))
    print('deltas vs twelve-question tree',dict(sorted(changes.items())))
    print('uniform',calls,dots)
    if full:
        n=raw=0
        for d in itertools.product(range(3),repeat=9):
            path=T.hear(lambda p:checked(cube,d,p))
            check(words.get(tuple(v for q,p,v in path))==path,'unknown branch')
            check(T.recover(path)==L.save(d),'raw input')
            n+=1
            raw+=len(path)
        print('all sheets',n,'raw calls',raw)
    return list(map(certificate,words.values()))


def lean(expected):
    folder=Path(__file__).resolve().parents[1]/'Lean'
    src="""import FifteenTradePay
open Xinghan.Marked Xinghan.Marked.Listen Xinghan.Marked.Listen.Hear
open Xinghan.Marked.Listen.Hear.Tree
def walk (x : State) : Physical → List (List Nat)
  | .stop => []
  | .fork p k =>
    let q := shape p
    let v := lamp q x
    ([rank q,fee p,v.toNat]++allWires.map (fun e => dots (assign p e)))::walk x (k v)
#eval (List.range 243).map fun n => walk (back n) Trade.offer
"""
    out=subprocess.run(['lean','-j','2','--stdin'],input=src,cwd=folder,encoding='utf8',
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
        env=dict(os.environ,LEAN_PATH=str(folder/'.lake'/'build'/'lib'/'lean')))
    check(out.returncode==0,out.stdout[:750])
    check(json.loads(out.stdout)==expected,'Lean transcripts')
    print('Lean thirteen-question tree checked, including all wires, query, fee, answer and branch order')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true')
    parser.add_argument('--lean',action='store_true')
    args=parser.parse_args()
    expected=full_run(args.full)
    if args.lean:lean(expected)
    print('PASS thirteen questions')
