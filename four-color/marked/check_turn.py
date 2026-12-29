"""Independent probes and finite examples. No route search enters the Lean proofs."""
from __future__ import annotations
import argparse
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import gcd
import random
import subprocess
import json
import os
from pathlib import Path
import check_census as CC
import turn as T
import turn_time as U
from turn import check
from census import WORDS

HERE=Path(__file__).resolve().parent
GHOST=[2,2,4,2,4,4,0,2,4,4,3,4,3,0,4,2,4,4,3,4,3,0,4,4,0,0,4,0,4,4,2]


def direction_maps():
    # Reconstruct the orientation from the six signed normals.
    def cross(a,b):
        return [(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3])for i in range(3)]
    def unit(j):
        return [(1-2*(j%2))*int(i==j//2)for i in range(3)]
    data=[]
    for p in permutations(range(6)):
        if any(p[k+1]!=p[k]^1 for k in (0,2,4)):continue
        if cross(unit(p[0]),unit(p[2]))!=unit(p[4]):continue
        data.append(tuple(next(j for j,v in enumerate(T.C.F.SIDES)if set(v)=={p[a],p[b]})
                      for a,b in T.C.F.SIDES))
    check(len(set(data))==24 and set(data)==set(T.TURNS),'rotations')
    one=lambda codes:[int(i in codes)for i in range(1,32)]
    left,right=one((11,12,18,21)),one((10,13,19,20))
    check(sum(u!=v for u,v in zip(left,right))==8,'four against four')
    for r in data:
        a=tuple(r[i]for i in T.A)
        check(CC.raw(left,a)==CC.raw(right,a),'fan should not resolve')
    check(CC.raw(left,T.route(8))!=CC.raw(right,T.route(8)),'B should separate the two lists')
    check(sum(GHOST)==84 and CC.raw(GHOST,[11,4,9,0,1])[2]==19,'extra row')
    for j in range(48):
        r=U.orientation(j)
        check(CC.raw(GHOST,r)==[84,42,18,6,0],'invisible vector')
        check(U.gauge([j])%2==(j>=24),'parity of one frame')
    print('24 rotations and 24 reflected frames; invisible heights and sign verified')


def decode_cases():
    rng=random.Random(824332)
    nc=0
    for k in (0,1):
        paths=[T.route(j)for j in T.ORDERS[k]]
        for d in (0,1,2,3,4,5,6,8,9,10,12,24,31,10**52,10**55+3):
            m=lambda x:x%d if d else x
            g=gcd(6,d) if d else 1
            for v in ([0]*31,list(T.UNIFORM),[rng.randrange(10**58)for _ in range(31)]):
                row=dict(modulus=d,panel=k,total=m(sum(v)),still=[
                    list(map(m,CC.raw(v,l)[1:]))for l in paths])
                z=[m(a)for a in v]
                check(row==T.readout(v,k,d),'orientation or reduction mismatch')
                expected=[[m(a+b*i*(d//g)) for a,b in zip(z,GHOST)]for i in range(g)]
                check(len(set(map(tuple,expected)))==g and sorted(T.decode(row))==sorted(expected),
                      'missing or spurious residues')
                row['extra']=m(CC.raw(v,[11,4,9,0,1])[2])
                check(T.decode(row)==[z],'missing joint reading')
                nc+=2
    row=T.readout(T.UNIFORM)
    for update in ({'panel':False},{'modulus':-1},{'extra':-1},{'extra':True},{'id':1}):
        try:T.decode({**row,**update})
        except ValueError:continue
        raise ValueError('record fields not checked')
    row['total']=0
    check(not T.decode(row),'impossible counts')
    print(nc,'decodings; also invalid records')


def vectors():
    # A completely separate numerical cross-check. The proof uses no catalogue
    # of feasible orders: its lower bound is a sum of six directed transfers.
    seen={}
    for path in permutations(range(12),5):
        # Five edges connecting all six faces form a tree.
        groups=list(range(6))
        for j in path:
            a,b=T.C.F.SIDES[j]
            x,y=groups[a],groups[b]
            if x==y:break
            groups=[x if z==y else z for z in groups]
        else:
            seen.setdefault(path[:4],path)
    costs={}
    for path in seen.values():
        x=tuple(next(i for i,e in enumerate(path,1)if w[e])for w in WORDS)
        costs.setdefault(x,path)
    check(len(costs)==1800,'different cost tables')
    return costs


def benchmark(N):
    data=vectors()
    V={tuple(T.lengths(U.orientation(j)))for j in range(48)}
    evaluate=lambda r:sum(a*b for a,b in zip(N,r))
    order=sorted((evaluate(h),h,p)for h,p in data.items())
    lookup={i:[0]*31 for i in range(31)}
    tied=set()
    for fee,h,p in order:
        weighted=6*fee+sum(h[i-1]for i in T.GROUPS[0])-sum(h[i-1]for i in T.GROUPS[4])
        check(weighted>=861,'potential too large')
        if weighted==861:tied.add(h)
    check(tied==V and len(V)==48,'equality set')
    check(order[0][0]==143,'baseline')
    for i in range(31):
        for j in range(31):
            lookup[i][j]=min(fee-h[i]+h[j]for fee,h,_ in order if fee<=151)
    fixed=min(max(fee+h[j]-h[i]-lookup[i][j]for i in range(31)for j in range(31))
              for fee,h,_ in order if fee<=151)
    check(fixed==8,'minimum worst excess')
    records=[U.SIX,list(T.BALANCED),T.ROSTER]+list(U.BASE.values())
    for v in records:
        r=U.price(v)
        check(r['band'] and r['gauge']%2==r['reflections']%2,'cost band or sign')
        m=len(v)
        worst=max(r['base']+r['delays'][j]-r['delays'][i]-m*lookup[i][j]
                  for i in range(31) for j in range(31))
        check(2*worst==9*m,'wrong maximum of average')
    check(lookup[21][0]==139 and T.lengths(T.A)[0]-T.lengths(T.A)[21]==4,'22 to 1')
    print('1800 cost profiles, 48 equalities, 31x31 moves, 8 vs 9/2')
    return list(lookup.values())


def samples():
    for pure in (False,True):
        for n in [*range(44),74,144,977]:
            v=U.cycle(n,pure)
            m=len(v)
            check(m==U.count(n,pure) and m>=8*n+9 and m%6==0 and
                  ((m==24 and pure and n==1)or m-6<8*n+9),'length')
            if pure:check(max(v)<24,'reflection')
            start=U.starts(n,pure)
            check(len(start)==n+1 and start[-1]+9<=m and
                  all(a+8<=b for a,b in zip(start,start[1:])),'overlap')
            for j in start:U.inverse9(tuple(v[j:j+9]))
    rng=random.Random(7382)
    passed=total=0
    for pure in (False,True):
        for n in range(11):
            v=U.cycle(n,pure)
            for d in range(10):
                cuts=sorted(rng.sample(range(1,len(v)),0 if not d else n))
                f=[rng.randrange(10)for _ in range(31)]
                seen=[f]
                stream=[]
                for t in range(len(v)):
                    if t in cuts:
                        f=f[:]
                        f[rng.randrange(31)]+=1
                        seen.append(f)
                    stream.append(f)
                rec=dict(changes=n,pure=pure,rounds=[CC.raw(x,U.orientation(i))
                    for x,i in zip(stream,v)])
                check(rec==U.observe(stream,n,pure),'time series')
                answer=U.recover(rec)
                if answer is not None:
                    check(answer in seen,'phantom')
                    check(all(CC.raw(answer,U.orientation(i))==r for i,r in zip(v,rec['rounds'])),
                          'spurious decode')
                    passed+=1
                if not cuts:check(answer==f,'missed static cohort')
                total+=1
    print(total,'streams',passed,'consistent',U.inverse9.cache_info().currsize,'distinct windows')
    check(U.recover(U.observe([T.UNIFORM]*18,1,False))==list(T.UNIFORM),'static')
    bad=U.observe([T.UNIFORM]*18,1,False)
    bad['rounds'][-1][0]+=1
    check(U.recover(bad)is None,'agreement check skipped')
    for replace in ({'pure':0},{'rounds':[]},{'changes':2},{'answers':1}):
        try:U.recover({**bad,**replace})
        except ValueError:continue
        raise ValueError('bad record accepted')


def lean():
    folder=HERE.parent/'Lean'
    src="""import FifteenTurnConstraint
open Xinghan.Marked.Listen.Hear.Faces
open Xinghan.Marked.Listen.Hear.Census
open Xinghan.Marked.Listen.Hear.Census.Turn
example (n : Nat) : ∀ L,DualUse n L → count false n≤List.length L := (universal n).2.2
example (n : Nat) (b : Bool) : Both b n (schedule b n) := (dual_control b n).1
example (d : Nat) (h : 0<d) : (∃ L,Compatible L ∧ Reads d L) ↔ pieces d=1 := frame_limit h
def keys (s : List Frame) := (canvas s).map (List.map loc)
#eval [dawn,dusk,mirrorSix,halfTurn,ring].map keys
#eval (List.range 10).map fun n => [keys (schedule false n),keys (schedule true n)]
"""
    z=subprocess.run(['lean','-j','2','--stdin'],cwd=folder,input=src,encoding='utf8',
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
        env=dict(os.environ,LEAN_PATH=str(folder/'.lake'/'build'/'lib'/'lean')))
    check(z.returncode==0,z.stdout[:540])
    raw=z.stdout.strip()
    a,t=json.JSONDecoder().raw_decode(raw)
    b=json.loads(raw[t:])
    plan=lambda v:[list(U.orientation(i))for i in v]
    check(a==[plan(v)for v in [*T.ORDERS,U.SIX,T.BALANCED,range(24)]],'frame mismatch')
    check(b==[[plan(U.cycle(n,p))for p in (False,True)]for n in range(10)],'cycle mismatch')
    print('Lean agrees with 25 direction lists')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',action='store_true')
    args=p.parse_args()
    N=CC.physical()
    check(N==list(T.UNIFORM),'physical distribution')
    direction_maps()
    decode_cases()
    lookup=benchmark(N)
    samples()
    if (HERE/'turn.html').exists():
        obj=json.loads((HERE/'turn.html').read_text('utf8').split(
            '<script id="tables" type="application/json">')[1].split('</script>')[0])
        check(obj['best']==lookup and obj['plans']==U.BASE and
              obj['A']==[list(T.route(i,T.A))for i in range(24)] and
              obj['B']==[list(U.orientation(i)) for i in range(48)] and obj['ghost']==GHOST
              and obj['common']==N,'browser data')
    if args.lean:lean()
    print('PASS equal-weight cycles, observation constraints and bounded changes')


if __name__=='__main__':main()
