"""Use the complete eight-vertex graph as an independent oracle. No network access."""
from collections import Counter
from itertools import permutations,product
from pathlib import Path
import argparse
import json
import os
import subprocess

from check_probe import tait
from foam import check
from probe import Return
from check_triple import raw
import listen as L

TRITS=range(3)
CAPS=tuple(product(TRITS,repeat=3))
ALL=tuple(product(TRITS,repeat=5))


def jump(d,e):
    return tuple((k+(i==e))%3 for i,k in enumerate(d,3))


def oracle(cube):
    # Build a lookup by summing all actual complete assignments at all caps.
    # The independent variables are the 9 point counts, with no fixed reference colours.
    # Group by binary parity masks on the 24 states to avoid a huge triple loop.
    powers=[[sum(1<<i for i,c in enumerate(cube) if c[e]==j)
             for j in TRITS] for e in range(12)]
    everything=2**len(cube)-1

    def rotated(bucket,e,x):
        if not x:return bucket
        g=powers[e]
        return tuple(sum(bucket[(k-x*j)%3]&g[j] for j in TRITS) for k in TRITS)

    # Each slot is the parity of the population with exponent 0,1,2.
    # Map the three bits to 1,omega,omega^2 and XOR the labels directly.
    def add(bucket):
        return (bucket[0].bit_count()&1)^((bucket[1].bit_count()&1)*2)^((bucket[2].bit_count()&1)*3)

    def run(e,bucket,d):
        if e==12:
            ans=[]
            for h in CAPS:
                m=bucket
                for i,x in enumerate(h):
                    m=rotated(m,i,x)
                ans.append(add(m))
            yield d,tuple(ans)
        else:
            for x in TRITS:yield from run(e+1,rotated(bucket,e,x),d+(x,))
    return dict(run(3,(everything,0,0),()))


def direct_cube(full):
    cube=tuple(tait(Return((L.PORTS,)+L.WEB)))
    check(len(cube)==24 and all(len(set(c[:3]))==3 for c in cube),'full states')
    check(all(sum(c[:3]==p for c in cube)==4 for p in permutations(TRITS)),'extensions')
    check({c[3:] for c in cube if c[:3]==L.PORTS}==set(L.ROOTS),'base extensions')
    old=L.save(L.tick(3)),L.save(L.tick(5))
    check(L.witness(*old)==(3,(0,1,0),1,0),'collision')
    print('same fee before, witness',old,L.witness(*old))
    check(all(L.back(L.rank(x))==x and L.save(L.fill(x))==x and
              L.recover(L.record(x))==x for x in ALL),'realize and recover')
    ids=[CAPS.index(h) for h in L.SIX]
    if full:
        tabs=oracle(cube)
        for i,d in enumerate(tabs):
            if i%313==0:
                check(tuple(raw(cube,h+d) for h in CAPS)==tabs[d],'direct cross-check')
        pts=tabs.keys()
    else:
        pts=[L.fill(x) for x in ALL]
        tabs={d:tuple(raw(cube,h+d) for h in CAPS) for d in {jump(t,i) for t in pts for i in L.SHORT}}
    groups=Counter()
    by_fee=set()
    table={}
    for d in pts:
        x=L.save(d)
        row=tabs[d]
        readings=tuple(tabs[jump(d,i)][j] for i in L.SHORT for j in ids)
        check(set(row)<={0,1} and readings==L.record(x) and L.recover(readings)==x,'raw recording')
        check(row==table.setdefault(L.sealed(x),row),'fixed histories')
        groups[x]+=1
        by_fee.add((row,sum(d)))
    check(set(groups.values())=={81 if full else 1} and len(groups)==243,'history counts')
    check(len(table)==len(set(table.values()))==10,'sealed classes')
    by_type=Counter(L.sealed(x) for x in groups.elements())
    if full:check(len(by_fee)==68 and by_type[0]==5103 and
                  all(by_type[i]==1620 for i in range(1,10)),'price and profile counts')
    print('tables',len(pts),'caps',len(pts)*27,'fixed',dict(sorted(by_type.items())),
          'open',len(groups),'fixed with fee',len(by_fee))
    return cube


def rank(rows):
    pivots={}
    for x in rows:
        while x:
            k=x.bit_length()
            if k not in pivots:
                pivots[k]=x
                break
            x^=pivots[k]
    return len(pivots)


def bounds(full):
    # One ray on each nonzero factor. Bits for arguments 1,omega are a dual binary basis.
    def row(step,h):
        fee=sum(step)+sum(h)
        focus=(-fee)%3
        change=L.save(step)[1:]
        w=tuple((a+h[1]-h[2])%3 for a in change)
        bit=sum(int((x+j)%3!=0)<<(2*i+j) for i,x in enumerate(w) for j in range(2))
        return focus,fee,bit
    fixed=[row(L.tick(i),h) for i in L.SHORT for h in L.SIX]
    check(len(fixed)==24 and sum(f for r,f,w in fixed)==54,'both costs')
    for r,fee in enumerate((21,16,17)):
        t=[(f,w) for i,f,w in fixed if r==i]
        check(len(t)==rank([w for f,w in t])==8 and sum(f for f,w in t)==fee,'group')
    if not full:return
    cheapest={}
    for d in product(TRITS,repeat=9):
        for h in CAPS:
            r,f,w=row(d,h)
            cheapest[r,w]=min(f,cheapest.get((r,w),f))
    for r in TRITS:
        t=sorted((f,w) for (i,w),f in cheapest.items() if i==r)
        basis=[]
        costs=[]
        for f,w in t:
            if rank(basis+[w])>len(basis):
                basis.append(w)
                costs.append(f)
        check(len(t)==81 and len(costs)==8 and sum(costs)==(21,16,17)[r],'independent minimum')
        print('total mod 3',r,'possible rows',len(t),'costs',costs)
    print('all caps and interior operations',27*3**9)


def negative():
    def damaged():
        a=list(L.record(L.back(130)))
        a[6:12]=L.six(1)  # locally legal, wrong total after the edit
        return a
    for f,x in ((L.save,[3]*9),(L.tick,2),(L.fill,[True]*5),(L.back,243),
                (L.recover,[0]*24),(L.recover,damaged()),(L.recover,[1]*24)):
        try:f(x)
        except ValueError:pass
        else:raise AssertionError('invalid input accepted')
    check(L.witness(L.save(L.tick(3)),L.save(L.tick(3))) is None,'self')


def lean():
    folder=Path(__file__).resolve().parents[1]/'Lean'
    source="""import FifteenListenTotal
open Xinghan.Marked Xinghan.Marked.Listen
def sample (n : Nat) : List Nat :=
  let d := fill (back n)
  let bits := plan24.map fun t => match line (answer (save (add d t.inside))) t.cap3 with
    | .lo => 0
    | .hi => 1
  [rank (save d),id3 (answer (save d))] ++ inner.map (fun i => dots (d i)) ++ bits
#eval (List.range 243).map sample
"""
    cmd=subprocess.run(['lean','-j','2','--stdin'],cwd=folder,encoding='utf8',input=source,
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
        env=dict(os.environ,LEAN_PATH=str(folder/'.lake'/'build'/'lib'/'lean')))
    check(cmd.returncode==0,cmd.stdout[:500])
    check(json.loads(cmd.stdout)==[[i,L.sealed(x),*L.fill(x),*L.record(x)]
        for i in range(243) for x in [L.back(i)]],'executable Lean')
    print('243 Lean names, five-edge writes and 5832 summary predictions')


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--full',action='store_true')
    cli.add_argument('--lean',action='store_true')
    args=cli.parse_args()
    negative()
    direct_cube(args.full)
    bounds(args.full)
    if args.lean:lean()
    print('PASS listen, fixed vs editable cube')
