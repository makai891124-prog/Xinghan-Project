"""Test the overlapping round plans with independent readings and change points."""
from __future__ import annotations
import argparse
from collections import Counter
from itertools import permutations
import json
import os
from pathlib import Path
import random
import subprocess

from foam import check
import census as C
import window as W
import check_census as CC


def schedule(d,n):
    # Start with whole blocks. The first and last routes change roles.
    r=9 if d>0 and d%2==0 else 8
    ids=[]
    for j in range(n+1):
        block=list(range(1,r+1))
        if j%2:block[0],block[-1]=block[-1],block[0]
        if ids:
            check(ids[-1]==block[0],'bad overlap')
            ids.pop()
        ids+=block
    return ids


def fixed(N):
    cost={i:sum(CC.raw(N,q))for i,q in enumerate(C.ORDERS,1)}
    for d in (0,2,3,4,5,6,128,101):
        for n in (*range(51),321,999):
            ids=schedule(d,n)
            check(W.plan(d,n)==ids,'schedule formula')
            check(W.cost(d,n)==sum(cost[i]for i in ids)==W.fee(ids),'price formula')
    print('424 schedules and costs')


def pairs(d,n):
    ids=schedule(d,n)
    vectors={i:tuple(tuple(CC.raw(W.alone(i),C.ORDERS[r-1]))for r in ids)for i in range(1,32)}
    out=Counter()
    for a,b in permutations(vectors,2):
        for cut in range(1,len(ids)):
            v=vectors[a][:cut]+vectors[b][cut:]
            which=[i for i,x in vectors.items() if x==v]
            check(len(which)<=1,'two possible stationary words')
            j=which[0] if which else 0
            kind='reject' if not j else 'last' if j==b else 'past' if j==a else 'absent'
            out[kind]+=1
            if n:check(kind!='absent','false stationary explanation')
            if a in (5,30) and b in (1,25,31):
                q=W.recover(dict(modulus=d,changes=n,rounds=[list(z)for z in v]))
                single=q if q is not None and sum(q)==1 else None
                check(single==(W.alone(j) if j else None),'known single-person mismatch')
                if n:check(q==single,'spurious multiple-person explanation')
    out['total']=sum(out.values())
    check(out==Counter(W.trials(ids)),'independent one-person test')
    return [out[t]for t in ('total','reject','past','last','absent')]


def many_parities(n):
    # Solve using a column basis of all time slots, independently of C.weights.
    ids=schedule(2,n)
    def encode(v):
        return sum(x<<(5*j+k) for j,t in enumerate(v)for k,x in enumerate(t))
    seen={i:tuple(CC.raw(W.alone(i),C.ORDERS[r-1])for r in ids) for i in range(1,32)}
    basis={}
    def reduce(x,w):
        while x:
            k=x.bit_length()
            if k not in basis:break
            a,b=basis[k]
            x^=a;w^=b
        return x,w
    for i,s in seen.items():
        x,w=reduce(encode(s),1<<i)
        check(x,'dependent')
        basis[x.bit_length()]=x,w
    ans=Counter()
    for a,b in permutations(seen,2):
        for k in range(1,len(ids)):
            y=encode(seen[a][:k]+seen[b][k:])
            rem,x=reduce(y,0)
            status=('reject'if rem else 'last'if x==1<<b else 'past'if x==1<<a else
                    'other'if x.bit_count()==1 else 'many')
            ans[status]+=1
    check(ans==Counter(W.unknown_size(n)),'unknown true population')
    if n:check(ans['many']==ans['other']==0,'never observed')
    print('parity alone',n,dict(ans))


def many():
    rng=random.Random(45166)
    ntest=matches=0
    for modulus in [0,2,3,4,5,6]:
        for n in range(7):
            ids=schedule(modulus,n)
            for mode in range(12):
                fixed=rng.randrange(n+1)
                cuts=sorted(rng.sample(range(1,len(ids)),fixed))
                bounds=[0,*cuts,len(ids)]
                groups=[]
                for _ in bounds[1:]:
                    v=[0]*31
                    for _ in range(38):v[rng.randrange(31)]+=1
                    groups.append(v)
                if mode<2:
                    step=modulus if modulus else 0
                    groups=[[x+step*rng.randrange(3)for x in groups[0]]for _ in groups]
                stream=[g for k,g in enumerate(groups) for _ in range(bounds[k+1]-bounds[k])]
                table=[CC.raw(v,C.ORDERS[r-1])for v,r in zip(stream,ids,strict=True)]
                rec={'modulus':modulus,'changes':n,
                     'rounds':[[a%modulus if modulus else a for a in v]for v in table]}
                check(W.measure(stream,modulus,n)==rec,'independent records')
                z=W.recover(rec)
                reduce=lambda g:[x%modulus if modulus else x for x in g]
                if z is not None:
                    check(z in [reduce(g)for g in groups],'returned vector never seen')
                    check(W.measure([z]*len(ids),modulus,n)==rec,'not a static explanation')
                    matches+=1
                if mode<2 or not fixed:check(z==reduce(groups[0]),'unnecessary rejection')
                ntest+=1
    print('mixed records',ntest,'stationary explanations',matches)


def bad():
    h=W.measure([W.alone(21)]*15,0,1)
    for v in ({'modulus':1},{'changes':True},{'changes':2},{'rounds':[[1]]*15},{'id':21}):
        try:W.recover({**h,**v})
        except ValueError:continue
        raise ValueError('malformed record accepted')
    h['rounds'][-1][0]+=1
    check(W.recover(h)is None,'inconsistent last row')
    ghost=W.measure([W.alone(5)]*4+[W.alone(25)]*5,2,0)
    check(W.recover(ghost)==W.alone(21),'drift not demonstrated')
    z=W.measure([W.alone(5)]*6+[W.alone(1)]*3,2,0)
    check(W.recover(z)==[int(i in (3,27,29))for i in range(1,32)],'phantom crowd')
    for l in C.ORDERS:
        lit=lambda i:next(k for k,e in enumerate(l) if C.WORDS[i-1][e])
        check(lit(30)in (lit(1),lit(31)),'last ambiguity')


def lean():
    folder=Path(__file__).resolve().parents[1]/'Lean'
    src="""import FifteenWindowAnswer
open Xinghan.Marked.Listen.Hear.Census
open Xinghan.Marked.Listen.Hear.Census.Window
open Xinghan.Marked.Listen.Hear.Faces
example (n : Nat) : Optimal 2 n (span 8 n) (budget 8 n (toll n)) (paired n) :=
  even (by decide) rfl n
example (n : Nat) : ∀ X, Protects 0 n X (ordinary n) :=
  fun X => observed.mp ((integers n).1.2.1 X)
def scheduleCodes (S : Schedule) := S.map fun l => l.map loc
#eval (List.range 10).map fun n => [scheduleCodes (ordinary n),scheduleCodes (paired n)]
#eval (List.range 10).map fun n => [budget 7 n 0,budget 8 n (toll n)]
"""
    z=subprocess.run(['lean','-j','2','--stdin'],cwd=folder,input=src,encoding='utf8',
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
        env=dict(os.environ,LEAN_PATH=str(folder/'.lake'/'build'/'lib'/'lean')))
    check(z.returncode==0,z.stdout[:480])
    data=z.stdout.strip()
    v,j=json.JSONDecoder().raw_decode(data)
    cost=json.loads(data[j:])
    check(v==[[[C.ORDERS[t-1]for t in schedule(d,n)]for d in (0,2)]
         for n in range(10)],'Lean round order')
    check(cost==[[W.cost(d,n)for d in (0,2)]for n in range(10)],'Lean prices')
    print('Lean agrees on 20 complete schedules and prices')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',action='store_true')
    args=p.parse_args()
    fixed(CC.physical())
    for d in (0,2):
        for n in (0,1):print(d,n,pairs(d,n))
    for n in (0,1):many_parities(n)
    many()
    bad()
    if args.lean:lean()
    print('PASS bounded changes, stationarity and endpoint counterexample')


if __name__=='__main__':main()
