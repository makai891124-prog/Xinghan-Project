"""Independent checks on a real cube, eight explicitly declared goals and Lean."""
from __future__ import annotations
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess

import aim as A
import fare as R
import listen as L
from check_hear import checked
from foam import check


def examples():
    plain=L.tick(None)
    corner=tuple(int(i in (3,4,6)) for i in range(3,12))
    check(plain!=corner and L.save(plain)==L.save(corner),'old sheets')
    u,v=L.tick(3),L.tick(5)
    check([L.rank(L.save(t)) for t in [u,v]]==[130,232],'different memories')
    for cap in product(range(3),repeat=3):
        check(checked(R.CUBE,u,cap+plain)==checked(R.CUBE,v,cap+plain),'outer')
    for i,j in [(130,232),(92,122)]:
        edge,cap,a,b=L.witness(L.back(i),L.back(j))
        p=cap+L.tick(edge)
        check(a!=b and [checked(R.CUBE,L.fill(L.back(k)),p) for k in (i,j)]==[a,b],
              'other experiment')
        print(i,j,p,a,b)
    check(R.fingerprint(92)==R.fingerprint(122)=='000111010110','single')
    u,v=R.fingerprint(8),R.fingerprint(17)
    check((u,v)==('110100110010','011010101100'),'mismatch')
    check(u[1]==v[1]=='1' and u[0]!=v[0],'first bright')
    print(8,u,17,v)


def inputs():
    for n,m in product(range(27),range(61)):yield n,m
    yield 10**9,10**9
    yield 10**9,22
    yield 11,10**9


def test():
    grid=[]
    window=0
    for n,m in inputs():
        ok=12<=n<24 and 5<=m<(24 if n==12 else 23)
        check(ok==A.separates(n,m),'window')
        window+=ok
        grid.append([A.RULINGS.index(A.evaluate(n,m,g))for g in A.GOALS])
    check(window==217,'size')
    check(len(set(zip(*grid)))==4,'four response functions')
    for n,m in [(0,0),(12,23),(13,23),(26,60)]:
        for i in range(1,256):
            choices=[g for k,g in enumerate(A.GOALS) if (i>>k)&1]
            out=A.compare(n,m,choices)
            verdict={A.evaluate(n,m,g)for g in choices}
            if out[0]=='ask':
                _,a,b=out
                check(a in choices and b in choices and A.evaluate(n,m,a)!=A.evaluate(n,m,b),'pair')
            else:check(out[0]=='clear' and verdict=={out[1]},'common')
    print(len(grid),'budgets x 8,',window,'separators, 1020 nonempty lists')
    return grid


def lean(grid):
    folder=Path(__file__).resolve().parents[1]/'Lean'
    src="""import FifteenTaskScope
open Xinghan.Marked.Listen.Hear.Task
def num : Ruling → Nat
  | .works => 0
  | .questions => 1
  | .dots => 2
  | .blind => 3

example (n m : Nat) (g : Aim) : evaluate n m g=.works ↔ Possible n m g :=
  (certified ..)
example (n m : Nat) : Separates n m ↔ 12≤n ∧ n<24 ∧ 5≤m ∧ m<cost n .memory :=
  window n m

def row (i j : Nat) := ([.memory,.printed,.light,.answers,.both,.original,.outside,.singles] : List Aim).map
    fun g => num (evaluate i j g)
#eval ((List.range 27).flatMap fun n => (List.range 61).map (row n)) ++
    [row (10^9) (10^9),row (10^9) 22,row 11 (10^9)]
"""
    result=subprocess.run(['lean','-j','2','--stdin'],input=src,cwd=folder,
        encoding='utf8',stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
        env=dict(os.environ,LEAN_PATH=str(folder/'.lake'/'build'/'lib'/'lean')))
    check(result.returncode==0,result.stdout[:780])
    check(json.loads(result.stdout)==grid,'Lean and Python')
    print('Lean and Python agree on',len(grid)*8,'verdicts')


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--lean',action='store_true')
    args=cli.parse_args()
    examples()
    grid=test()
    if args.lean:lean(grid)
    print('PASS cube tasks and budgets')
