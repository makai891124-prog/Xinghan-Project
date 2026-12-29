"""Two exact queries on each side of a three-edge cut, then a cheapest global marking.

Uncolored input. 'Boundary' is a triple of distinct shared edge IDs. Each
side uses each such ID once and each private ID twice. The union is named
0..m-1. The two lists of stars may also describe nonplanar graphs.
"""
from __future__ import annotations

import argparse
from collections import Counter
from itertools import permutations
import json
from pathlib import Path

from branch import Card, keep, open_gate, read_leg, unpack
from foam import check
from needle import evaluate, MUL


def inspect(stars,ports):
    check(len(ports)==len(set(ports))==3,'three different ports')
    check(all(len(t)==3 for t in stars),'expected triples')
    counts=Counter(e for t in stars for e in t)
    check(all(type(e) is int and e>=0 for e in (*ports,*counts)),'nonnegative edge names')
    inside=counts.keys()-set(ports)
    check(all(counts[e]==1 for e in ports),'boundary once')
    check(all(counts[e]==2 for e in inside),'private edge twice')
    return inside


def validate(left,right,ports):
    p,q=inspect(left,ports),inspect(right,ports)
    check(not (p&q),'unexpected shared name')
    m=len(p)+len(q)+3
    check(p|q|set(ports)==set(range(m)),'use contiguous edge names starting at zero')
    return m


def make(left='cube',right='cube',order=(0,1,2),i=0,j=0):
    """Delete one vertex from each example and join the dangling ends in given order."""
    from examples import cases
    def half(g,i,labels,offset):
        check(not g.circles and 0<=i<len(g.stars),'vertex')
        links=dict(zip(g.stars[i],labels))
        check(len(links)==3,'loop at removed vertex')
        for e in range(g.n):
            if e not in links:
                links[e]=offset
                offset+=1
        return tuple(tuple(links[e] for e in row) for k,row in enumerate(g.stars) if k!=i),offset
    a=cases()
    check(sorted(order)==[0,1,2],'permutation')
    l,n=half(a[left],i,(0,1,2),3)
    r,end=half(a[right],j,tuple(order),n)
    check(validate(l,r,(0,1,2))==end,'join')
    return l,r,(0,1,2)


def layout(side,ports,beam=48):
    """Heuristic search for a cheap valid input order. Never prunes a marking."""
    check(type(beam) is int and beam>0,'layout budget')
    if any(len(set(t))<3 for t in side):return tuple(side)
    # Compare a few partial layouts using open-leg counts only.
    # The retained rows for any chosen order are still exact.
    ids={x:i for i,x in enumerate(sorted({e for t in side for e in t}))}
    masks=[sum(1<<ids[x] for x in t) for t in side]
    states={0:(0,0,(),0)}
    for _ in side:
        new={}
        for used,(hi,cost,path,cut) in states.items():
            candidates=[i for i in range(len(side)) if not used&(1<<i)]
            active=[i for i in candidates if masks[i]&cut]
            for i in active or candidates:
                u=used|(1<<i)
                width=(cut|masks[i]).bit_count()
                step=cut^masks[i]
                item=(max(hi,width),cost+3**step.bit_count(),path+(i,),step)
                if u not in new or item<new[u]:new[u]=item
        states=dict(sorted(new.items(),key=lambda a:a[1])[:beam])
    order=min(states.values())[2]
    check(sorted(order)==list(range(len(side))),'vertex permutation')
    return tuple(side[i] for i in order)


def convert(cut,ports):
    """The positive and reflected seed exponents in stored column order."""
    return tuple(tuple((t*ports.index(e))%3 for e in cut) for t in (1,2))


def pool(side,ports):
    """Same gate, leg, sorted-pivot and tie sequence as Triple.poolOpen."""
    inside=inspect(side,ports)
    if any(len(set(t))<3 for t in side):
        return [],ports,dict(tried=0,peak=0,width=0,rank=0)
    rows=[Card(None,0,{():1})]
    s=()
    tried=peak=width=0
    def take(items):
        nonlocal tried,peak,width
        b=list(items)
        tried+=len(b)
        w=keep(b)
        peak=max(peak,len(w))
        width=max(width,len(s))
        return w
    for t in side:
        old=s
        s=tuple(e for e in t if e not in old)+old
        rows=take(open_gate(t,old,rows))
        for e in t:
            if e in old and e in inside:
                before=s
                s=tuple(k for k in s if k!=e)
                rows=take(read_leg(e,before,rows,{}))
        if not rows:break
    if rows:check(len(s)==3 and set(s)==set(ports),'port order')
    check(len(rows)<=6,'at most six surviving columns')
    return rows,s,dict(tried=tried,peak=peak,width=width,rank=len(rows))


def response(mode,c):
    if mode is None or len(set(c))<3:return 0
    r,j=mode
    x,y,_=c
    return 1+(r*x+j*(y-x))%3


def summary(row,s,ports):
    c=tuple(ports.index(e) for e in s)
    q=row.row[c]
    mode=(row.cost%3,q-1)
    check(all(row.row.get(tuple(a[ports.index(e)] for e in s),0)==response(mode,a)
              for a in permutations(range(3))),'lost covariance')
    check(len(row.row)==6,'bad support')
    return mode


def choose(pool,s,ports,m):
    if not pool:return []
    a,b=convert(s,ports)
    for row in pool:summary(row,s,ports)
    first=min(pool,key=lambda x:x.cost)
    u=first.row[a]
    other=min((r for r in pool if r.row[b]^MUL[u][r.row[a]]),key=lambda x:x.cost,default=None)
    best=[first]
    if other and other.cost==first.cost:
        check(other.row[a]!=u,'different reference')
        best.append(other)
    def emit(x):
        tag=unpack(x.path,m)
        check(sum(tag)==x.cost,'cost')
        return dict(cost=x.cost,phase=x.row[a]-1,dots=tag)
    return list(map(emit,best))


def report(side,ports,m):
    cards,s,stats=pool(side,ports)
    return dict(stats=stats,tickets=choose(cards,s,ports,m))


def tip(r,j):
    return ((-r-1)%3,1,0) if j==0 else ((-r)%3,0,0)


def signal(left,right,h):
    if left is None or right is None:return 0
    return int((left[0]+right[0]+sum(h))%3==0 and (left[1]+right[1]+h[1]-h[2])%3!=0)


def pick(left,right):
    if (left[0]['phase']+right[0]['phase'])%3!=0:return 0,0
    if len(left)>1:return 1,0
    return 0,int(len(right)>1)


def solve(left,right,ports,*,reorder=False):
    ports=tuple(ports)
    left,right=[tuple(map(tuple,f)) for f in (left,right)]
    m=validate(left,right,ports)
    if reorder:left,right=layout(left,ports),layout(right,ports)
    p,q=report(left,ports,m),report(right,ports,m)
    result=dict(left=p,right=q,cost=None,dots=None)
    l,r=p['tickets'],q['tickets']
    if not l or not r:return result
    i,j=pick(l,r)
    x,y=l[i],r[j]
    u=x['cost']+y['cost']
    s=(x['phase']+y['phase'])%3
    h=tip(u%3,s)
    d=[a+b for a,b in zip(x['dots'],y['dots'])]
    for e,t in zip(ports,h):d[e]=t
    cost=u+sum(h)
    check(sum(d)==cost and sum(d)%3==0,'spliced cost')
    check(evaluate(left+right,d)==1,'direct reconstruction')
    first=u+sum(tip(u%3,(l[0]['phase']+r[0]['phase'])%3))
    result.update(cost=cost,dots=tuple(d),selected=(i,j),wires=h,
        first_only=first,locked=bool(u%3==0 and s==0))
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--left',default='cube')
    parser.add_argument('--right',default='cube')
    parser.add_argument('--order',default='012')
    parser.add_argument('--file',type=Path,help='JSON object with keys left, right, ports')
    parser.add_argument('--given-order',action='store_true',help='use vertex order as supplied')
    a=parser.parse_args()
    if a.file:
        data=json.loads(a.file.read_bytes())
        inputs=tuple(data[k] for k in ('left','right','ports'))
    else:inputs=make(a.left,a.right,tuple(map(int,a.order)))
    print(json.dumps(solve(*inputs,reorder=not a.given_order),separators=(',',':')))


if __name__=='__main__':main()
