"""Construct a shortest equal-weight dual-purpose cycle. No dependencies.

Costs compare stationary lists. The time promise concerns an explanation
occurring at some point. Only raw counts, no persistent participant identity.
"""
from __future__ import annotations
import argparse
from functools import lru_cache
from fractions import Fraction
import json
from pathlib import Path

import turn as T
from turn import check

BASE={
    'main':[0,1,2,12,13,14,16,17,18,3,15,19],
    'dual':[0,21,16,28,35,3,18,12,15,7,8,13,19,14,17,2,46,1],
    'three':[0,12,14,2,19,16,21,4,10,9,4,19,23,21,7,15,0,10,9,5,21,16,15,23,7,3,0,16,8,13],
    'five':[0,14,13,3,17,1,20,6,18,6,15,11,2,17,12,20,1,8,11,4,17,18,12,14,5,6,9,10,22,21,3,4,16,1,8,10,5,20,22,18,12,22],
    'stride':[0,2,23,18,20,9,14,10,17,19,8,12,11,7,1,4,15,13,6,3,5,22,16,21],
}
AT={'main':[0],'dual':[0,9],'three':[0,8,16],'five':[0,8,16,24,32],'stride':[0,8,16]}
REFLECT=(5,6,11,1,8)
SIX=[7,8,21,28,35,46]


def orientation(key):
    check(type(key)is int and 0<=key<48,'unknown frame')
    return T.route(key%24,T.B if key<24 else REFLECT)


def count(n,pure):
    check(type(n)is int and n>=0 and type(pure)is bool,'changes and reflection permission')
    return 24 if pure and n==1 else 6*((8*(n+1)+6)//6)


def blocks(n,pure):
    count(n,pure)
    q,r=divmod(n,3)
    if r==0:return q,'main'
    if r==2:return q,'three'
    if not pure:return q,'dual'
    if n==1:return 0,'stride'
    return q-1,'five'


def cycle(n,pure):
    q,end=blocks(n,pure)
    return BASE['stride']*q+BASE[end]


def starts(n,pure):
    q,end=blocks(n,pure)
    offsets=list(range(0,q*24,8))
    return offsets+[q*24+t for t in AT[end][:n+1-len(offsets)]]


def timing(order):
    return tuple(T.lengths(orientation(i)) for i in order)


def gauge(order):
    return sum(sum(x[i-1]for i in (1,4,16))+sum(x[i-1]==5 for i in (7,28,14))
               for x in timing(order))


def price(order):
    check(order,'empty list')
    n=len(order)
    delays=[sum(x)for x in zip(*timing(order))]
    total=sum(a*b for a,b in zip(delays,T.UNIFORM,strict=True))
    reflections=sum(i>=24 for i in order)
    return dict(size=n,base=total,delays=delays,reflections=reflections,
        gauge=gauge(order),band=(total==143*n and min(delays)*6>=8*n and
        max(delays)*6<=14*n and all(delays[i-1]*6>=11*n for i in T.GROUPS[0]+T.GROUPS[4])))


@lru_cache(None)
def inverse9(keys):
    """Keep independent rows, then form a rational inverse. Values are exact."""
    rows=T.C.rows([orientation(k) for k in keys])
    pivot={}
    pick=[]
    for i,u in enumerate(rows):
        x=list(map(Fraction,u))
        for j,r in pivot.items():
            m=x[j]
            if m:x=[a-b*m for a,b in zip(x,r,strict=True)]
        if not any(x):continue
        j=next(j for j,z in enumerate(x)if z)
        pivot[j]=[v/x[j]for v in x]
        pick.append(i)
    check(len(pick)==31,'not a complete panel')
    return pick,T.C.inverse([rows[i] for i in pick])[1]


def decode9(keys,rows):
    check(len(keys)==len(rows)==9,'nine directions')
    idx,inv=inverse9(tuple(keys))
    y=[rows[0][0]]+[t for r in rows for t in r[1:]]
    raw=[T.C.dot(w,[y[i]for i in idx])for w in inv]
    if any(v.denominator!=1 or v<0 for v in raw):return None
    x=list(map(int,raw))
    return x if rows==[T.observe(x,orientation(k))for k in keys]else None


def observe(cohorts,n,pure):
    return dict(changes=n,pure=pure,
        rounds=[T.observe(x,orientation(i))for x,i in zip(cohorts,cycle(n,pure),strict=True)])


def recover(obj):
    check(type(obj)is dict and set(obj)=={'changes','pure','rounds'},'record fields')
    n,pure,r=obj['changes'],obj['pure'],obj['rounds']
    check(type(r)is list and len(r)==count(n,pure) and all(
        type(v)is list and len(v)==5 and all(type(t)is int and t>=0 for t in v) for v in r),'records')
    path=cycle(n,pure)
    x=decode9(path[:9],r[:9])
    return x if x is not None and all(T.observe(x,orientation(k))==a for k,a in zip(path,r))else None


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('record',type=Path,nargs='?',help='anonymous history exported by turn.html')
    p.add_argument('--changes',type=int,default=1)
    p.add_argument('--pure',action='store_true',help='disallow reflections of B')
    p.add_argument('--orders',action='store_true',help='print every direction and five edges')
    a=p.parse_args()
    if a.record:
        x=recover(json.loads(a.record.read_bytes()))
        print('no stationary explanation'if x is None else json.dumps(x))
        if x is not None:print('visit only, if change bound correct. No endpoint guarantee.')
        return
    n=a.changes
    check(n>=0,'negative change limit')
    print('minimum rounds',count(n,a.pure))
    if n>10000 and not a.orders:
        print('use --orders for full expansion')
        return
    ids=cycle(n,a.pure)
    c=price(ids)
    print('reflections',c['reflections'],'parity tally',c['gauge'],'benchmark',c['base'])
    print('attains optimal cost band',c['band'])
    win=starts(n,a.pure)
    if len(win)<=200:print('start rounds (1-based)',[v+1 for v in win])
    if a.orders:
        for i,t in enumerate(ids,1):print(i,t,orientation(t))


if __name__=='__main__':main()
