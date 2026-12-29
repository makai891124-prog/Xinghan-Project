"""Check a light lower-bound certificate and both recovery policies independently.

The verifier below only uses physical cube words and sets of their identifiers.
It never calls the optimizer when reading a supplied certificate.
"""
from __future__ import annotations
from pathlib import Path
from collections import defaultdict
import argparse
import json
import os
import subprocess

import fare
from foam import check

DECK=tuple(sorted(fare.SHEETS))
SHEETS={i:fare.fingerprint(i)for i in DECK}
WORDS=sorted(set(SHEETS.values()))
BINS={w:[i for i,v in SHEETS.items()if v==w]for w in WORDS}
NUM={w:1<<k for k,w in enumerate(WORDS)}
GROUPS=tuple(frozenset(w for w in WORDS if w[e]=='0')for e in range(12))


def eligible(w):
    # Criterion on the word alone. A different attainable, nonzero word
    # fitting inside its support would mimic every dark observation.
    def included(v):return all(t=='0' or f=='1' for t,f in zip(v,w))
    return sum(included(v) for v in WORDS)==1


QUALIFIED=frozenset(filter(eligible,WORDS))


def table(bound,weights,score):
    check(type(bound)is dict,'bound not a map')
    check(all(type(t)is int for t in bound.values()),'noninteger bound')
    key=lambda g:str(sum(NUM[w]for w in g))
    initial=frozenset(WORDS)
    check(bound.get('0',1)<=0 and bound.get(key(initial))==score,'boundary values')
    seen=set()
    todo=[initial]
    tight=0
    while todo:
        s=todo.pop()
        if s in seen:continue
        seen.add(s)
        value=bound[key(s)]
        fee=sum(weights[w]for w in s)
        for k,group in enumerate(GROUPS):
            next_set=s&group
            rhs=fee+bound[key(next_set)]
            check(value<=rhs,'one-step inequality failed')
            tight+=int(value==rhs)
            if next_set not in seen:todo.append(next_set)
    check(set(bound)==set(map(key,seen)) and len(seen)==163,'uncovered or extra cells')
    return tight


def verify(record):
    counts=record['counts']
    check(isinstance(counts,list) and len(counts)==81 and all(type(x)is int and x>=0 for x in counts),'counts')
    check(all(type(x)is int for x in [record['total'],*record['costs'],record['rebate'],*record['early']]),'prices')
    check(len(record['costs'])==3,'three prices')
    f=dict(zip(DECK,counts,strict=True))
    weights={w:sum(f[i] for i in BINS[w]) for w in WORDS}
    total=sum(counts)
    check(total==record['total'],'population')
    word=record['word']
    check(word in QUALIFIED and BINS[word]==record['early'],'early target')
    check(weights[word]==record['rebate']==max(weights[w]for w in QUALIFIED),'maximum eligible mass')
    check(record['costs'][1:]==[5*total-record['rebate'],5*total],'recovery costs')
    for j,name in enumerate(['light','answers','both']):
        path=record[name]
        check(type(path)is list and len(path)==5 and all(type(i)is int and 0<=i<12 for i in path),'five steps')
        observed=defaultdict(set)
        saved=[]
        spent=0
        for i in DECK:
            w=SHEETS[i]
            b=''.join(w[e]for e in path)
            check('1' in b,'coverage on a real memory, even if the weight is zero')
            n=(b.index('1')+1 if j==0 else 4 if j==1 and b.startswith('0000') else 5)
            if j==1 and n==4:saved.append(i)
            observed[b[:n]].add(w)
            spent+=n*f[i]
        if j>0:check(len(observed)==31 and all(len(v)==1 for v in observed.values()),'decoding')
        if j==1:check(saved==record['early'],'all and only the named early inputs')
        check(spent==record['costs'][j],'primal cost')
    return table(record['potential'],weights,record['costs'][0])


def corrupted(result):
    def patch(k,v):return {**result,k:v}
    bound=dict(result['potential'])
    # Changing this entry upwards must break its tight outgoing inequality.
    u=str((1<<31)-1)
    for key in bound:
        if key not in (u,'0'):
            bound[key]+=1
            break
    cases=[patch('costs',[0,399,405]),patch('answers',[0]*5),
           patch('word',SHEETS[137]),patch('potential',bound),
           patch('potential',{**bound,'0':2}),patch('early',[]),patch('counts',[-1]*81),
           patch('counts',[True]*81),patch('potential',{k:v for k,v in bound.items() if k!=key})]
    for obj in cases:
        try:verify(obj)
        except (ValueError,KeyError,TypeError):continue
        raise ValueError('invalid record passed')
    print('rejected',len(cases),'changes')


def compare_lean(records):
    folder=Path(__file__).resolve().parents[1]/'Lean'
    rows=[[r['light'],r['answers'],r['both']] for r in records]
    src="""import FifteenPriorDual
open Xinghan.Marked Xinghan.Marked.Listen Xinghan.Marked.Listen.Hear
open Xinghan.Marked.Listen.Hear.Tree Xinghan.Marked.Listen.Hear.Prior
example (W : Weights) : ∃ V l, Bound W V ∧ List.length l=5 ∧ Faces.Connected l ∧
    V (Mean.dimmed [])=pay W (halt l) ∧
    ∀ s,Task.Single s → Faces.Wins s → V (Mean.dimmed [])≤pay W s := duality W
def orders : List (List (List Nat)) := """+json.dumps(rows)+"""
def lengths (i : Nat) (paths : List (List Nat)) :=
  let x := back i
  let a := paths[0]!.map Faces.rim
  let b := paths[1]!.map Faces.rim
  let c := paths[2]!.map Faces.rim
  let p := Faces.along (b.take 4)
  let k := Mean.saveLast p (wire paths[1]![4]!)
  ([halt a,k,Task.fixed (Faces.along c)] : List Physical).map
    fun s => (see x (translate shape s)).length
#eval orders.map fun row => (List.range 81).map fun k => lengths (3*k+2) row
"""
    result=subprocess.run(['lean','-j','2','--stdin'],input=src,cwd=folder,
        encoding='utf8',stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
        env=dict(os.environ,LEAN_PATH=str(folder/'.lake'/'build'/'lib'/'lean')))
    check(result.returncode==0,result.stdout[:640])
    for record,a in zip(records,json.loads(result.stdout),strict=True):
        out=[sum(u*v for u,v in zip(record['counts'],col,strict=True))for col in zip(*a,strict=True)]
        check(out==record['costs'],'Lean price mismatch')
        for i,p in zip(DECK,a,strict=True):
            w=SHEETS[i]
            expected=''.join(w[j]for j in record['light']).index('1')+1
            check(p==[expected,4 if i in record['early'] else 5,5],'Lean path')
    print('Lean agrees on',len(records)*81*3,'lengths')


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--lean',action='store_true')
    cli.add_argument('certificate',type=Path,nargs='?')
    args=cli.parse_args()
    check(len(QUALIFIED)==28 and sorted(i for w in WORDS if w not in QUALIFIED for i in BINS[w])==[137,140,143],'eligible')
    if args.certificate:
        records=[json.loads(args.certificate.read_bytes())]
        verify(records[0])
    else:
        import prior
        records=[]
        for name,f in prior.cases().items():
            r=prior.solve(f)
            print(name,r['total'],r['costs'],'tight',verify(r))
            records.append(r)
        corrupted(records[0])
        for n in DECK:
            special=dict.fromkeys(DECK,0)
            special[n]=1
            r=prior.solve(special)
            verify(r)
            check(r['costs']==[1,5 if n in (137,140,143) else 4,5],'singleton')
        print('all 81 one-memory frequency vectors checked')
    if args.lean:compare_lean(records)
    print('PASS optimal weighted cube policies')


if __name__=='__main__':main()
