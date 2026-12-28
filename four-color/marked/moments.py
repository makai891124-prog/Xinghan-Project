"""Exact dot threshold for two compatible movies on one fixed boundary.

One boundary star pins 1,w,w^2. Independent boundary edges give coordinates.
The sparse algebra is F4[t]/(t_i^4-t_i), not the cube-zero seed quotient.
No boundary or facet colors are supplied or enumerated by this construction.
"""
from __future__ import annotations
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import reduce
from operator import xor
from foam import faces, check, forms, indices, reductions
from graft import rref

# 1,w,w^2 have labels 1,2,3. Characteristic two, so field addition is XOR.
TIMES = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
SQUARE = (0,1,3,2)

@dataclass(frozen=True)
class Movie:
    net: tuple
    film: tuple
    # Map a physical edge to its name in the movie's local frame.
    transform: dict
    labels: dict
    factors: tuple
    seeds: int

def orient(t):
    return min(t,t[1:]+t[:1],t[2:]+t[:2])

def movie(g,film,transform=None):
    g=tuple(tuple(v) for v in g)
    t=tuple(tuple(m) for m in film)
    k=g
    for m in t:
        k=dict(reductions(k))[m]
    check(not k,'incomplete half')
    seeds,fs,labels=forms(t)
    n=len(seeds)
    rows=tuple(1<<i for i in range(n))+tuple(fs)
    if transform is None:
        transform={i:i for i in labels}
    tr={i:transform[i] for i in labels}
    check(set(tr.values())==set(labels),'physical edge names')
    check(Counter(map(orient,g))==
          Counter(orient(tuple(tr[i] for i in v)) for v in g),'bad planar rotation')
    labs={e:labels[tr[e]] for e in tr}
    check(set(labs.values())==set(rows),'all factors must have boundary representatives')
    check(all(reduce(xor,(labs[e] for e in v))==0 for v in g),'local parity')
    return Movie(g,t,tr,labs,rows,n)

def boundary_order(g):
    """Grow a basis along the connected graph, starting at one vertex."""
    at=defaultdict(list)
    for i,v in enumerate(g):
        for e in v:
            at[e].append(i)
    seen=set()
    queue=[0]
    for i in queue:
        if i in seen:
            continue
        seen.add(i)
        for e in g[i]:
            yield e
            queue.append(sum(at[e])-i)
    check(len(seen)==len(g),'expected connected boundary')

def coordinates(left,right):
    """Joint kernel, including zeros. Express all rows in physical pivot edges."""
    check(Counter(map(orient,left.net))==Counter(map(orient,right.net)),'different planar nets')
    check(left.net,'need an anchor')
    l,r=left.seeds,right.seeds
    free,reduce_row=rref([v^(right.labels[e]<<l) for e,v in left.labels.items()],l+r)
    projected={e:reduce_row(v) for e,v in left.labels.items()}
    piv={}
    keys=[]
    def express(a):
        b=0
        while a:
            z=a.bit_length()-1
            if z not in piv:
                break
            x,y=piv[z]
            a,b=a^x,b^y
        return a,b
    for e in boundary_order(left.net):
        a,b=express(projected[e])
        if a:
            piv[a.bit_length()-1]=(a,b^(1<<len(keys)))
            keys.append(e)
    check(len(keys)==len(free),'an invisible independent coordinate')
    def convert(row):
        a,b=express(reduce_row(row))
        check(not a,'basis incomplete')
        return b
    label={e:convert(u) for e,u in left.labels.items()}
    check(all(label[e]==convert(f<<l) for e,f in right.labels.items()),'boundary mismatch')
    check(all(label[e]==1<<i for i,e in enumerate(keys)),'not physical axes')
    rows=[convert(x) for x in left.factors]+[convert(x<<l) for x in right.factors]
    check(set(label.values())==set(rows),'visibility after gluing')
    degree2=3*(l+r)-len(rows)
    return keys,label,rows,degree2

def toggle(out,key,value):
    c=out.get(key,0)^value
    if c: out[key]=c
    else: out.pop(key,None)

def times_linear(poly,mask,power):
    """Multiply by an affine form or its square, reducing by x^4=x."""
    check(power in (1,2),'linear or Frobenius')
    const=mask&3
    if power==2:
        const=SQUARE[const]
    out={}
    if const:
        out={k:TIMES[v][const] for k,v in poly.items()}
    for i in indices(mask>>2):
        b=2*i
        for k,v in poly.items():
            old=(k>>b)&3
            new=1+(old+power-1)%3
            toggle(out,k+((new-old)<<b),v)
    return out

class Frontier(Exception):
    pass

def weights(rows,limit=None):
    """Return (product of all cup and zip forms on both sides)^2 as a function."""
    p={0:1}
    if 0 in rows:
        return {}
    for m,n in sorted(Counter(rows).items(),key=lambda z:(z[0].bit_length(),z[0])):
        power=1+(2*n-1)%3
        for d in (1,2):
            if power&d:
                p=times_linear(p,m,d)
                if limit is not None and len(p)>limit:
                    raise Frontier('term cap')
                if not p:
                    return {}
    return p

def digits(k,n):
    return [(k>>(2*i))&3 for i in range(n)]

def total_degree(k):
    return sum(digits(k,(k.bit_length()+1)//2))

def at_top(p,keys):
    """Minimum order in the pinned trace, before checking geometric degree."""
    k=len(keys)-2
    check(k>=0 and p,'empty support')
    a=max(p,key=lambda z:(total_degree(z),int(p[z]!=1),-z))
    h=total_degree(a)
    m=3*k-h
    top=p[a]
    powers=digits(a,k)
    dots=[e for e,d in zip(keys[2:],powers,strict=True) for _ in range(3-d)]
    check(len(dots)==m,'wrong complement')
    if top==1:
        dots.append(keys[1])  # multiply once by w before the trace
    return dict(free=k,terms=len(p),degree=h,gap=m,powers=powers,coefficient=top,
                threshold=len(dots),base_dots=dots)

def trace_value(p,label,dots,k):
    for e in dots:
        p=times_linear(p,label[e],1)
    x=p.get(4**k-1,0)
    return x^SQUARE[x]

def certificate(left,right,limit=None):
    keys,lab,rows,d2=coordinates(left,right)
    out=dict(rank=len(keys),axes=keys,twice_budget=d2)
    if 0 in rows:
        return dict(out,status='forced_zero',dead_edges=sorted(e for e in lab if lab[e]==0))
    check(len(keys)>=2,'rank without a zero edge')
    check([lab[e] for e in left.net[0]]==[1,2,3],'anchor')
    try:
        p=weights(rows,limit)
    except Frontier:
        return dict(out,status='budget')
    if not p:
        return dict(out,status='zero_function')
    check(d2%2==0,'odd homogeneous degree with a state')
    out.update(at_top(p,keys))
    D=d2//2
    check(trace_value(p,lab,out['base_dots'],out['free'])==1,'wrong pinned signal')
    if D<out['threshold']:
        return dict(out,status='too_few')
    dots=out['base_dots']+[keys[0]]*(D-out['threshold'])
    check(trace_value(p,lab,dots,out['free'])==1,'failed padding')
    return dict(out,status='one',dots=dots)
