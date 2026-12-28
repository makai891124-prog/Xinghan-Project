"""Build a two-dot response from two actual films. No Tait coloring as input.

The chart uses only four binary linear coordinates, independent of length.
No disk-color enumeration. The independent polynomial audit lives in
check_span.py and is never imported here.
"""
from __future__ import annotations
from dataclasses import dataclass, replace
from itertools import combinations
from functools import lru_cache
from pathlib import Path
import argparse
import json

from foam import check, faces
from moments import coordinates, movie, weights, trace_value, SQUARE
from spheres import belts, dual

DIR = Path(__file__).resolve().parent/"checks"
FRESH = (1,3,4,6,7,8,9,10,11,12,13,14)
PROBES = ((31,19,4),(29,25,4))
BASIS = (4,0,18,27)


@lru_cache(None)
def base(j):
    data = json.loads((DIR/"span-input.json").read_bytes())[str(j)]
    g = dual(belts(*( (4,3) if j in (40,119) else (5,1))))
    check(sorted(data["order"]) == list(range(len(g))), "wrong vertex order")
    # The order chooses one presentation of the same oriented map.
    # No cyclic order or physical edge name changes.
    m = movie([g[i] for i in data["order"]],data["steps"])
    return replace(m,net=g)


def splice_maps(n):
    previous=(4,0,8)
    for i in range(n):
        now=dict(zip((2,5,0),previous))
        now.update({k:36+12*i+j for j,k in enumerate(FRESH)})
        yield now
        previous=tuple(now[k] for k in (4,6,9))


def graph(n):
    check(type(n) is int and n>=0,"nonnegative length")
    x,h=base(40).net,base(2).net
    check(x[0]==(4,0,8) and h[0]==(2,0,5) and h[6]==(9,4,6),"bad cut")
    out=list(x[1:] if n else x)
    for i,now in enumerate(splice_maps(n)):
        for j in (1,2,3,4,5,7,8,9):
            out.append(tuple(now[e] for e in h[j]))
        if i+1==n:
            out.append(tuple(now[e] for e in h[6]))
    out=tuple(out)
    check(len(out)==24+8*n and len(faces(out))==14+4*n,"bad rotation")
    return out


def legal(net,colors):
    return all({colors[e] for e in t}=={1,2,3} for t in net)


@lru_cache(None)
def unit(j):
    a,b=base(2),base(10 if j else 5)
    keys,lab,rows,d2=coordinates(a,b)
    check(d2==6 and keys==[2,0] and weights(rows)=={0:1},"nontransparent section")
    ports=[SQUARE[lab[e]] for e in range(15)]
    check([ports[e] for e in (2,5,0,4,6,9)]==[1,2,3]*2,"frame mismatch")
    return tuple(ports[e] for e in FRESH)


@lru_cache(None)
def source(which=40):
    m=base(which)
    keys,lab,rows,d2=coordinates(m,m)
    check(d2==4 and len(keys)==4 and keys[:2]==[4,0],"wrong central degree")
    p=weights(rows)
    # The 15 nonzero forms on four coordinates include every original
    # edge as well as every future edge. Compute the field-function trace.
    T=tuple(tuple(trace_value(p,range(16),(i,j),2) for j in range(16)) for i in range(16))
    check(set(v for r in T for v in r)<={0,1},"nonbinary")
    return tuple(lab[e] for e in range(36)),T


@dataclass(frozen=True)
class Reader:
    word: tuple
    masks: tuple
    trace: tuple

    def bit(self,e,f):
        check(0<=e<len(self.masks) and 0<=f<len(self.masks),"edge out of range")
        return self.trace[self.masks[e]][self.masks[f]]

    def signature(self,e,cols):
        return tuple(self.bit(e,j) for j in cols)

    def row(self,e):
        return tuple(self.bit(e,f) for f in range(len(self.masks)))

    def paint(self,cols):
        # Three entries per edge. No access to a chosen hidden state.
        def color(e):
            u,v,w=self.signature(e,cols)
            return (u^v) + 2*(v^w)
        check(len(cols)==3,"three columns")
        return tuple(color(e) for e in range(len(self.masks)))

    def recover(self):
        # Works even when this function is given only the two-dot oracle.
        return tuple(self.bit(18,f) for f in range(40,len(self.masks),12))


def reader(word,which=40):
    w=tuple(word)
    check(all(type(i) in (bool,int) and i in (0,1) for i in w),"binary word")
    check(which==40 or (which==119 and not w),"nonstandard core")
    masks,T=source(which)
    labels=masks+tuple(e for b in w for e in unit(b))
    return Reader(w,labels,T)


def columns(bit,edges):
    """Partition by equal physical rows, using just the trustworthy bit query.
    Use full comparisons. In the chain only nine distinct rows survive.
    """
    edges=list(edges)
    groups={}
    for e in edges:
        key=tuple(bit(e,h) for h in edges)
        groups.setdefault(key,[]).append(e)
    return list(groups.values())


def choose(bit,reps):
    """For this family there are exactly six successful triples of classes.
    In a general matrix use the stronger mixed-triple condition explicitly.
    """
    return [cols for cols in combinations(reps,3)
            if all(0<sum(bit(e,f) for f in cols)<3 for e in reps)]


def row_from_four(first,second):
    a,b,c,d=first
    return sum(i&j for i,j in zip((c^a,d^b,a,b),second))%2


def limits(m,errors):
    check(m>=0 and errors>=0,"negative budget")
    return dict(adaptive=m*(errors+1)+errors if m else 0, fixed=m*(2*errors+1))


def report(w):
    r=reader(w)
    g=graph(len(w))
    c,d=[r.paint(t) for t in PROBES]
    check(legal(g,c) and legal(g,d) and r.recover()==tuple(w),"lost a constraint")
    return dict(word="".join(map(str,w)),vertices=len(g),edges=len(c),
                dots=[18,18],value=r.bit(18,18),read_back=list(r.recover()),
                first=list(c),second=list(d),errors_one=limits(len(w),1))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("word",nargs="?",default="0101")
    p.add_argument("--choose",action="store_true",help="also search by physical readings alone (quadratic)")
    a=p.parse_args()
    check(set(a.word)<={"0","1"},"use a string of zeroes and ones")
    word=tuple(map(int,a.word))
    ans=report(word)
    if a.choose:
        r=reader(word)
        rows=columns(r.bit,range(len(r.masks)))
        ans["representatives"]=[s[0] for s in rows]
        ans["working_triples"]=choose(r.bit,ans["representatives"])
    print(json.dumps(ans,indent=2))
