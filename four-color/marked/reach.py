"""A fixed spherical web with a dark or a distant two-dot response.

D, C and S select self-pairings from the archive. The letters are *histories*,
not edge colors. The constructor uses a polynomial moment and the three
ports of each triangular seam, without a previously known coloring.
"""
from __future__ import annotations
from dataclasses import dataclass,replace
from functools import lru_cache,reduce
import argparse,json,operator
from itertools import product

from contact import blocks
from span import DIR,base,splice_maps
from belt import attach_rung
from moments import coordinates,weights,times_linear,TIMES,SQUARE,movie
from foam import check,faces

ARMS=(4,0,8)
LIT=(18,19,21,22,24,25,26,27,30,32,34,35)
FAR=(22,24,25,26,28,32,33,34,36,37)
NAMES={"D":131,"C":22,"S":40}
SOURCE=(1,2,1)
MID=((1,1,0),(1,2,1),(2,1,1))
GOAL=((1,2,2),(2,1,2))


@lru_cache(None)
def parts():
    src=json.loads((DIR/"contact-input.json").read_bytes())
    items={i:m for i,m,_ in blocks()}
    # One more zip. Keep the vertex order required by the archived movie.
    b=items[20]
    order=next(item["order"] for item in src["items"] if item["origin"]==20)
    g,st=attach_rung(b.net,25,34)
    y=replace(movie([g[i] for i in order+[24,25]],(st,)+b.film),net=g)
    check(st==("zip",38,25,36,34,37),"rung")
    out={k:items[u] for k,u in NAMES.items()}
    check(all(m.net==base(40).net and m.net[0]==ARMS for m in out.values()),"left roots")
    return dict(out,Y=y)


def arc(a,b):
    """Face distance through a triangle, with known distances to its ports."""
    return min(x+y for x,y in zip(a,b,strict=True))


def cost(m):
    check(type(m) is int and m>=0,"chain length")
    # M^5=M^2+2 in the min-plus semiring. The starting row stabilizes at 1.
    repetitions,k=divmod(max(0,m-1),3)
    v=SOURCE
    for _ in range(k+1 if m else 0):
        v=tuple(arc(v,col) for col in zip(*MID))
    u,w=[arc(v,t)+1+2*repetitions for t in GOAL]
    check(min(u,w)==3+(2*m+1)//3,"hops")
    return (u,22) if u<=w else (w,26)


def tail(m):
    check(type(m) is int and m>=0,"length")
    cut=ARMS if not m else tuple(36+12*(m-1)+i for i in (2,3,6))
    order=dict(zip((4,8,0),cut))
    fresh=sorted(set(range(39))-set(ARMS))
    order.update({e:36+12*m+i for i,e in enumerate(fresh)})
    return order


def physical(m):
    X,H,Y=parts()["C"].net,base(2).net,parts()["Y"].net
    out=list(X[1:])
    for tr in splice_maps(m):
        out.extend(tuple(tr[i] for i in v) for j,v in enumerate(H) if j not in (0,6))
    tr=tail(m)
    out.extend(tuple(tr[i] for i in v) for v in Y[1:])
    check(len(out)==48+8*m and len(faces(out))==26+4*m,"size")
    return tuple(out)


@dataclass(frozen=True)
class Pinned:
    budget:int
    axes:tuple
    mask:tuple
    factors:tuple
    W:dict

    def moment(self,*marks):
        """Amplitude and the first-order coefficient described in reach-proof.md.
        For a self-double the variation mask is the XOR of the one-side
        factors and of the marked edge labels, with multiplicities.
        """
        p=self.W
        rows=tuple(self.mask[i] for i in marks)
        for x in rows:
            p=times_linear(p,x,1)
        idx=4**(len(self.axes)-2)-1
        delta=reduce(operator.xor,self.factors+rows,0)
        d=times_linear(p,delta,1)
        return p.get(idx,0),d.get(idx,0)


@lru_cache(None)
def pin(code):
    x=parts()[code]
    keys,lab,rows,d=coordinates(x,x)
    side=len(rows)//2
    check(rows[:side]==rows[side:] and keys[:2]==[4,0],"pinning")
    check(d==(6 if code=="Y" else 4), "budget")
    p=Pinned(d//2,tuple(keys),tuple(lab[i] for i in range(len(lab))),tuple(rows[:side]),weights(rows))
    check(p.moment()==(0,0),"missing unmarked cancellation")
    return p


def join(u,v):
    value=TIMES[u][SQUARE[v]]
    return value^SQUARE[value]


@lru_cache(None)
def support(k):
    a,b=pin(k),pin("Y")
    left=[a.moment(i)[0] for i in range(36)]
    right=[b.moment(i)[0] for i in range(39)]
    on=frozenset((i,j) for i,u in enumerate(left) for j,v in enumerate(right) if join(u,v))
    check(on==(frozenset() if k=="D" else frozenset(product(LIT,FAR))),"cross support")
    check(all(a.moment(i)==b.moment(i)==(0,0) for i in range(18)),"near values")
    return on


def bright_pairs(k,m):
    tr=tail(m)
    return frozenset((i,tr[j]) for i,j in support(k))


def choose(k,m):
    active=support(k)
    if not active:
        return None
    steps,j=cost(m)
    check((18,j) in active,"no witness")
    return dict(pair=[18,tail(m)[j]],hops=steps)


def tap(i):
    check(i>0,"indices start at 1")
    return 40+12*(i-1)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--length",type=int,default=8)
    p.add_argument("--left",choices=tuple(NAMES),default="S")
    args=p.parse_args()
    m=args.length
    print(json.dumps(dict(vertices=48+8*m,edges=72+12*m,left=args.left,
                          bright=len(bright_pairs(args.left,m)),nearest=choose(args.left,m))))
