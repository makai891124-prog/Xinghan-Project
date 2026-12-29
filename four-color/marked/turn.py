"""Rotate a single five-edge question list. Exact arithmetic, standard library.

Measurements are anonymous survivor counts on *one fixed population*.
With no extra reading, all solutions are found from a single scalar 6z=u.
"""
from __future__ import annotations
import argparse
from functools import lru_cache
from itertools import permutations,product
import json
from math import gcd
from pathlib import Path
import census as C
from census import check

A=(0,4,8,1,3)
B=(5,6,1,11,0)
AXES=((0,1),(2,3),(4,5))
ROSTER=(16,11,3,5,8,21,6,13,15,7,4,22,10,1,20,18,9,0,2,12,14,17,19,23)
# Same 17 directions. The two readouts below need not be in time order.
ORDERS=((16,11,3,5,8,21,6,15,13),(7,4,15,22,10,1,20,18,9))
SKIP=((16,17,29,32,33,36),(24,25,29,32,33,36))
PAIR=C.shade(C.EXTRA)
GROUPS=((1,2,4,8,16,31),(3,5,9,10,12,15,17,18,20,23,27,29),
        (6,24,30),(11,13,19,21),(7,14,22,25,26,28))
UNIFORM=tuple(next(w for g,w in zip(GROUPS,(2,3,1,6,1)) if j in g)for j in range(1,32))
BALANCED=(0,1,2,3,12,13,14,15,16,17,18,19)


def rotations():
    edges={frozenset(t):i for i,t in enumerate(C.F.SIDES)}
    for p in permutations(range(3)):
        swaps=sum(a>b for j,a in enumerate(p)for b in p[j+1:])
        for flips in product((0,1),repeat=3):
            if (swaps+sum(flips))%2:continue
            image=tuple(2*p[i]+(j^flips[i])for i in range(3)for j in (0,1))
            yield tuple(edges[frozenset((image[i],image[j]))]for i,j in C.F.SIDES)


TURNS=tuple(rotations())


def route(i,base=B):
    return tuple(TURNS[i][e] for e in base)


@lru_cache(None)
def lengths(path):
    return tuple(next(j for j,e in enumerate(path,1)if w[e])for w in C.WORDS)


def observe(counts,path,d=0):
    check(len(counts)==31 and all(type(x)is int and x>=0 for x in counts),'31 counts')
    return [C.read(C.dot(row,counts),d)for row in C.rows([path])]


def readout(counts,k=0,d=0,extra=False):
    check(type(k)is int and k in (0,1),'panel number')
    check(type(d)is int and d>=0,'modulus')
    r=[observe(counts,route(i),d)for i in ORDERS[k]]
    out=dict(modulus=d,panel=k,total=r[0][0],still=[a[1:]for a in r])
    if extra:out['extra']=C.read(C.dot(PAIR,counts),d)
    return out


@lru_cache(None)
def key(k):
    M=C.rows([route(j)for j in ORDERS[k]])
    idx=[i for i in range(1,len(M))if i not in SKIP[k]]
    S=[M[i]for i in idx]
    d,_=C.inverse([M[0]]+S)
    check(abs(d)==6,'expected index six')
    unit,inv=C.inverse([PAIR]+S)
    check(abs(unit)==1,'expected unimodular matrix')
    T=[[int(z)for z in r]for r in inv]
    coefficients=[sum(col)for col in zip(*T)]
    check(abs(coefficients[0])==6,'unexpected total coefficient')
    return idx,T,coefficients


def roots(c,t,d):
    check(abs(c)==6,'six')
    if c<0:t=-t
    if not d:return []if t%6 else [t//6]
    g=gcd(6,d)
    if t%g:return []
    m=d//g
    a=(t//g)*pow(6//g,-1,m)%m
    return [a+i*m for i in range(g)]


def decode(obj):
    """All compatible nonnegative histograms (residues if d>0)."""
    fields={'panel','modulus','total','still'}
    check(type(obj)is dict and set(obj)in (fields,fields|{'extra'}),'fields')
    k,d,r=obj['panel'],obj['modulus'],obj['still']
    check(type(k)is int and k in (0,1)and type(d)is int and d>=0,'panel/modulus')
    check(type(r)is list and len(r)==9 and all(type(v)is list and len(v)==4 for v in r),'9 x 4 rows')
    y=[obj['total']]+[v for row in r for v in row]
    check(all(type(v)is int and v>=0 and (not d or v<d)for v in
              y+([obj['extra']]if 'extra'in obj else [])),'count range')
    idx,T,b=key(k)
    u=[y[i]for i in idx]
    t=y[0]-C.dot(b[1:],u)
    ans=[]
    for z in roots(b[0],t,d):
        if 'extra'in obj and z!=obj['extra']:continue
        x=[C.read(C.dot(w,[z]+u),d)for w in T]
        if min(x)>=0 and readout(x,k,d,'extra'in obj)==obj:ans.append(x)
    return ans


def panel(counts):
    return [observe(counts,route(j))for j in ROSTER]


def agreed(rows):
    """Check two panels and every surplus reading. No final-state promise."""
    check(type(rows)is list and len(rows)in (17,24)and all(type(r)is list and len(r)==5 and
          all(type(x)is int and x>=0 for x in r)for r in rows),'17 or 24 rows')
    records=dict(zip(ROSTER[:len(rows)],rows))
    views=[]
    for k,s in enumerate(ORDERS):
        v=decode(dict(modulus=0,panel=k,total=records[s[0]][0],still=[records[i][1:]for i in s]))
        if len(v)!=1:return None
        views.append(v[0])
    return views[0]if views[0]==views[1]and panel(views[0])[:len(rows)]==rows else None


def bill(counts,path):
    return C.dot(counts,lengths(tuple(path)))


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('record',type=Path,nargs='?',help='anonymous JSON from turn.html')
    args=cli.parse_args()
    if args.record:
        print(json.dumps(decode(json.loads(args.record.read_bytes()))))
    else:
        for k in (0,1):
            for d in (0,2,3,5,6,12):
                for pair in (False,True):
                    print('panel',k,'modulus',d,'pair',pair,'answers',
                          len(decode(readout(UNIFORM,k,d,pair))))
        print('two windows agree',agreed(panel(UNIFORM))==list(UNIFORM))
        for path in (A,B):
            print('baseline, then move a person from 22 to 1')
            shift=list(UNIFORM)
            shift[21]-=1
            shift[0]+=1
            print(path,bill(UNIFORM,path),bill(shift,path))
            print('total over 24 rotations',sum(bill(shift,route(i,path))for i in ROSTER))
