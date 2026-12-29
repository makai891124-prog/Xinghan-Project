"""Replay of the three physical policies on a shared cube, plus small local witnesses."""
from __future__ import annotations
import argparse
from collections import Counter
from itertools import combinations_with_replacement,product
import json
import os
from pathlib import Path
import subprocess
import fare
from foam import check
from check_hear import checked
import listen as L
import mean as M


def verify():
    rows=[]
    history={}
    cohorts={}
    for i in M.DECK:
        samples=[]
        bits=tuple(map(int,fare.fingerprint(i)))
        for name in ['light','answers','both']:
            asks=[]
            def lamp(e):
                key=name,tuple(asks)
                check(history.setdefault(key,e)==e,'next action uses nothing else')
                value=checked(fare.CUBE,L.fill(L.back(i)),fare.SINGLE[e])
                asks.append((e,value))
                return value
            path,word=M.play(name,lamp)
            check(asks==path and (path,word)==M.example(i)[name],'path')
            if name!='light':check(word==bits,'answer')
            if name!='answers':check(any(b for _,b in path),'bright')
            if len(path)==4 and name=='answers':check(not any(b for _,b in path),'short')
            samples.append(len(path))
        cohorts.setdefault(bits,[]).append([i,*samples])
        rows.append([i,*samples])
    check(len(cohorts)==31,'words')
    check(all(len({tuple(v[1:])for v in r})==1 for r in cohorts.values()),'one leaf per word')
    totals=[sum(r[j]for r in rows)for j in range(1,4)]
    check(totals==[143,399,405],'prices')
    stop=[r[0]for r in rows if r[2]==4]
    check(stop==[14,26,38,182,206,212],'six')
    print('across memories',totals,'early',stop)
    print('one per word',[sum(r[0][j]for r in cohorts.values())for j in range(1,4)])
    for j in range(1,4):print(j,sorted(Counter(r[j]for r in rows).items()))
    return rows


def evidence():
    dark=[{i for i in M.DECK if fare.read(i,q)==0}for q in fare.SINGLE]
    check(all(len(a)==41 for a in dark),'one')
    check(min(len(a&b)for a,b in product(dark,repeat=2))==14,'two')
    def look(es):
        v=set(M.DECK)
        sizes=[len(v)]
        for e in es:
            v=v&dark[e]
            sizes.append(len(v))
        return sizes
    scenarios=Counter()
    for t in combinations_with_replacement(range(12),3):
        for e in range(12):
            _,_,_,a,b=look(t+(e,))
            check(a>=5 and b>=1 and a+b>=7,'prefix')
            if a+b==7:scenarios[a,b]+=1
    check(set(scenarios)=={(5,2),(6,1)},'two routes')
    check(look(M.LIGHT)==[81,41,14,5,2,0],'route')
    check(look(M.SHEET)==[81,41,21,11,6,0],'sheet')
    print('three then one',364*12,'equality cases',scenarios)


def lean(samples):
    folder=Path(__file__).resolve().parents[1]/'Lean'
    src="""import FifteenMeanBest
open Xinghan.Marked Xinghan.Marked.Listen Xinghan.Marked.Listen.Hear
open Xinghan.Marked.Listen.Hear.Tree Xinghan.Marked.Listen.Hear.Mean
example : Minimum Faces.Wins 143 ∧ Minimum Task.Relays 399 ∧
    Minimum (fun s => Faces.Wins s ∧ Task.Relays s) 405 := three_prices
def runOne (x : State) (s : Physical) := (see x (translate shape s)).length
example (x : State) (s : Physical) : runOne x s=(execute (fill x) s).length := by
  rw [shape_real,saved];rfl
#eval (List.range 81).map fun j =>
  let i := 3*j+2
  i::[Mean.find, shortRun, Task.fivePlan].map (runOne (back i))
"""
    result=subprocess.run(['lean','-j','2','--stdin'],input=src,cwd=folder,
        encoding='utf8',stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
        env=dict(os.environ,LEAN_PATH=str(folder/'.lake'/'build'/'lib'/'lean')))
    check(result.returncode==0,result.stdout[:680])
    check(samples==json.loads(result.stdout),'Lean physical paths')
    print('Lean and physical emulator agree on 243 path lengths')


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--lean',action='store_true')
    args=cli.parse_args()
    s=verify()
    evidence()
    if args.lean:lean(s)
    print('PASS three unit-probe minima')
