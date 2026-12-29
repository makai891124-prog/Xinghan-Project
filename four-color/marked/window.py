"""A test of stationary explanations in the presence of bounded changes.

A match certifies a visit if the stated change bound is correct. It does
not establish stationarity or the identity of the final population.
"""
from __future__ import annotations
import argparse
from collections import Counter
from functools import lru_cache
from itertools import permutations
import json
from pathlib import Path

import census as C
from census import check

BILLS=[143]*8+[149]


def width(d):
    check(type(d)is int and d>=0 and d!=1,'use d=0 or d >= 2')
    return 9 if d and d%2==0 else 8


def plan(d,n):
    check(type(n)is int and n>=0,'nonnegative change bound')
    w=width(d)
    a,b=1,w
    ids=[]
    for _ in range(n+1):
        ids.extend([a,*range(2,w)])
        a,b=b,a
    return ids+[a]


def fee(routes):
    return sum(BILLS[r-1]for r in routes)


def cost(d,n):
    w=width(d)
    return 143*((w-1)*(n+1)+1)+(6*(n//2+1)if w==9 else 0)


def alone(i):
    check(type(i)is int and 1<=i<=31,'card index')
    return [int(j==i)for j in range(1,32)]


@lru_cache(None)
def questions(r):
    return C.rows([C.ORDERS[r-1]])


def observe(X,r,d):
    check(len(X)==31 and all(type(t)is int and t>=0 for t in X),'31 counts')
    return [C.read(C.dot(q,X),d)for q in questions(r)]


def measure(stream,d,n):
    return dict(modulus=d,changes=n,
        rounds=[observe(x,r,d)for x,r in zip(stream,plan(d,n),strict=True)])


def recover(obj):
    """Return the only compatible static vector, or None if the readings disagree."""
    check(type(obj)is dict and set(obj)=={'modulus','changes','rounds'},'record fields')
    d,n,R=obj['modulus'],obj['changes'],obj['rounds']
    w=width(d)
    check(type(n)is int and n>=0 and type(R)is list and len(R)==(n+1)*(w-1)+1,
          'number of rounds')
    check(all(type(row)is list and len(row)==5 and all(
        type(x)is int and x>=0 and (d==0 or x<d)for x in row)for row in R),'counts')
    first=dict(modulus=d,total=R[0][0],still=[r[1:]for r in R[:8]])
    if w==9:first['extra']=R[8][2]
    ans=C.decode(first)
    if not ans:return None
    check(len(ans)==1,'ambiguous fixed explanation')
    x=ans[0]
    return x if all(observe(x,r,d)==t for t,r in zip(R,plan(d,n),strict=True))else None


def first(i,r):
    return next(k for k,e in enumerate(C.ORDERS[r-1],1)if C.WORDS[i-1][e])


def trials(ids):
    """Ordered changes when it is known that only one card is held."""
    book={i:tuple(first(i,r)for r in ids)for i in range(1,32)}
    rev={v:i for i,v in book.items()}
    check(len(rev)==31,'stationary individual cards collide')
    out=Counter()
    for a,b in permutations(book,2):
        for k in range(1,len(ids)):
            j=rev.get(book[a][:k]+book[b][k:])
            out['reject' if j is None else 'past' if j==a else
                'last' if j==b else 'absent']+=1
    return dict(total=sum(out.values()),**{k:out[k]for k in ('reject','past','last','absent')})


def unknown_size(n):
    """A single person switches, but the reader only knows total parity."""
    ids=plan(2,n)
    def masks(v):
        hits=[first(v,r)for r in ids]
        return 1+sum(1<<(4*i+k) for i,h in enumerate(hits)for k in range(1,h))
    cols={i:masks(i)for i in range(1,32)}
    inv=[sum((v%2)<<j for j,v in enumerate(row))for row in C.weights(1)]
    summary=Counter()
    for a,b in permutations(cols,2):
        for cut in range(1,len(ids)):
            past=(1<<(4*cut+1))-1
            data=(cols[a]&past)|(cols[b]&~past)
            candidate=[j for j,row in enumerate(inv,1)if (data&row).bit_count()%2]
            test=0
            for j in candidate:test^=cols[j]
            tag=('reject' if test!=data else 'past' if candidate==[a] else
                 'last' if candidate==[b] else 'other' if len(candidate)==1 else 'many')
            summary[tag]+=1
    return {k:summary[k]for k in ('reject','past','last','other','many')}


def example(d,n,a,b,gap):
    ids=plan(d,n)
    stream=[alone(a if i<gap else b)for i in range(len(ids))]
    data=measure(stream,d,n)
    ans=recover(data)
    print('rounds',ids,'benchmark',fee(ids))
    print('first hits',[sum(v)for v in data['rounds']])
    print('nonzero groups',None if ans is None else [i+1 for i,x in enumerate(ans)if x])
    print('actual number of changes',int(0<gap<len(ids)and a!=b),'assumed at most',n)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('record',type=Path,nargs='?',help='anonymous JSON exported by window.html')
    p.add_argument('--changes',type=int,default=1)
    p.add_argument('--modulus',type=int,default=0)
    args=p.parse_args()
    if args.record:
        obj=json.loads(args.record.read_bytes())
        x=recover(obj)
        print('no stationary explanation'if x is None else json.dumps(x))
        if x is not None:print('visit only if the change bound holds, final state not certified')
    else:
        m,d=args.changes,args.modulus
        ids=plan(d,m)
        print('width',width(d),'length',len(ids),'benchmark',fee(ids))
        if len(ids)<=101:
            example(d,m,5,25,4)
            example(d,m,30,31,len(ids)-1)
        for v in (0,2):
            for k in range(2):print('one person known',v,k,trials(plan(v,k)))
        for k in range(2):print('only total parity known',k,unknown_size(k))


if __name__=='__main__':main()
