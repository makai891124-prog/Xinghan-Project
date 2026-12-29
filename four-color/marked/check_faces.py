"""Independent cube evaluation, face inversion, all subsets, optional Lean check."""
from __future__ import annotations
import argparse
from collections import Counter,defaultdict
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import fare
import faces as F
import listen as L
from foam import check


def reverse():
    bins=defaultdict(list)
    sheets=[]
    for n in fare.SHEETS:
        x=L.back(n)
        f=F.picture(x)
        raw=tuple(map(int,fare.fingerprint(n)))
        check(raw==F.answers(f) and f[0]==0 and any(raw),'direct field sum')
        bins[f].append(n)
        sheets.append([n,*f,*raw])
    check(len(bins)==31 and len(fare.CUBE)==24,'shape')
    counts=Counter(map(len,bins.values()))
    check(counts=={1:9,2:6,3:12,6:4},'fibres')
    for f in product(range(2),repeat=6):
        ids=sorted(map(L.rank,F.solve(f)))
        check(ids==bins.get(F.normalize(f),[]),'inverse')
    check(sorted(map(L.rank,F.solve((0,1,0,1,0,1))))==[14,26,38,182,206,212],'six')
    check(sorted(map(L.rank,F.solve((0,1,0,1,0,0))))==[92,122,134],'three')
    print('memory count : number of words',sorted(counts.items()))
    return sheets


def sets(sheets):
    stats=Counter()
    for mask in range(4096):
        edges=[i for i in range(12) if mask>>i&1]
        f,part=F.recover((e,0) for e in edges)
        connected=len(set(part))==1
        obs={tuple(s[7+e] for e in edges) for s in sheets}
        hits=tuple(0 for _ in edges) not in obs
        complete=len(obs)==31
        check(connected==hits==complete,'subset criteria')
        if connected:stats[len(edges)]+=1
        else:
            lost=tuple(int(t!=0) for t in part)
            x=next(F.solve(lost))
            answer=sheets[(L.rank(x)-2)//3][7:]
            check(any(answer) and all(not answer[e] for e in edges),'dark witness')
        for s in sheets[::7]:
            word,tag=F.recover((e,s[7+e]) for e in edges)
            check(tag==part and all((word[i]^s[1+i])==s[1+tag[i]] for i in range(6)),'propagation')
    check(min(stats)==5 and stats[5]==384,'minimum trees')
    for s in sheets:
        f,part=F.recover((e,s[7+e])for e in F.BASIS)
        check(tuple(s[1:7])==f and len(set(part))==1,'basis')
    for query in ([(0,0),(1,1),(2,0)],[(1,0),(1,1)]):
        try:F.recover(query)
        except ValueError:pass
        else:raise AssertionError('inconsistency missed')
    print('connected by size',sorted(stats.items()),'total',sum(stats.values()))


def lean(sheets):
    folder=Path(__file__).resolve().parents[1]/'Lean'
    src="""import FifteenFacesHunt
open Xinghan.Marked Xinghan.Marked.Listen Xinghan.Marked.Listen.Hear
open Xinghan.Marked.Listen.Hear.Tree Xinghan.Marked.Listen.Hear.Faces
def row (n : Nat) : List Nat :=
  let x := back n
  let r := Faces.read x
  [n,0,r.mate.toNat,r.front.toNat,r.back.toNat,r.near.toNat,r.far.toNat] ++
    allWires.map (fun e => (lamp (shape (wire e)) x).toNat)
#eval (List.range 81).map (fun i => row (3*i+2))
#eval (List.range 32).map (fun i => cards (people (attach (card i))))
"""
    out=subprocess.run(['lean','-j','2','--stdin'],input=src,cwd=folder,encoding='utf8',
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
        env=dict(os.environ,LEAN_PATH=str(folder/'.lake'/'build'/'lib'/'lean')))
    check(out.returncode==0,out.stdout[:750])
    t=out.stdout.strip()
    first,i=json.JSONDecoder().raw_decode(t)
    check(first==sheets,'Lean records')
    counts=json.loads(t[i:])
    check(counts==[len(list(F.solve([0]+[(n>>j)&1 for j in range(5)]))) for n in range(32)],'Lean fibres')
    print('Lean 81 records and 32 multiplicities')


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--lean',action='store_true')
    args=cli.parse_args()
    sheets=reverse()
    sets(sheets)
    if args.lean:lean(sheets)
    print('PASS six faces')
