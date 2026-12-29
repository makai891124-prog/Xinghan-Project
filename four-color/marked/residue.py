"""Recover the entire unpinned foam polynomial by a single top coefficient.

Inputs are two records with a common physical boundary. No admissible coloring
is supplied or generated. There is no division at a singular specialization.
All exponents in this file are ordinary degrees, not quantum degrees.
"""
from __future__ import annotations
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache,reduce
from itertools import chain
from operator import or_
import argparse,json
from foam import indices,check
from moments import coordinates,Frontier,movie


@dataclass(frozen=True)
class System:
    axes:tuple
    label:dict
    factors:tuple
    disks:int

    @property
    def rank(self):
        return self.disks-len(self.axes)

    @property
    def degree2(self):
        return 3*self.disks-len(self.factors)


def system(a,b):
    keys,lab,rows,d2=coordinates(a,b)
    data=System(tuple(keys),lab,tuple(rows),a.seeds+b.seeds)
    check(data.degree2==d2 and data.rank>=0,"bad rank")
    return data


def toggle(p,x):
    if x in p:
        p.remove(x)
    else:
        p.add(x)


@lru_cache(None)
def normal(k):
    """T^k modulo T^4 = d*T^2 + p*T, as (power of T, d, p)."""
    check(k>=0,"negative power")
    if k<4:
        return ((k,0,0),)
    ans=set()
    for a,b,c in normal(k-2):
        toggle(ans,(a,b+1,c))
    for a,b,c in normal(k-3):
        toggle(ans,(a,b,c+1))
    return tuple(sorted(ans))


def times(table,mask,dotted):
    """Rows multiply by L, marks by (s+L)^2 in characteristic two."""
    shifts=[2*i for i in indices(mask)]
    out=set()
    for t,a,b,c in table:
        if dotted:
            toggle(out,(t,a+2,b,c))
        for u in shifts:
            i=(t>>u)&3
            for j,d,p in normal(i+1+int(dotted)):
                toggle(out,(t+((j-i)<<u),a,b+d,c+p))
    return out


def plan(inputs,h,order):
    """Release a coordinate only when it has had its last appearance."""
    items=Counter(inputs)
    live=0
    done=set()
    for i in range(h):
        def score(j):
            mask=1<<j
            adjacent=[f for f in items if f[0]&mask]
            join=reduce(or_,(f[0]for f in adjacent),live)
            return (join.bit_count(),sum(items[f]for f in adjacent),j)
        remain=(u for u in range(h) if u not in done)
        j=min(remain,key=score) if order is None else order[i]
        done.add(j)
        group=[f for f in items if f[0]>>j&1]
        group.sort(key=lambda q:((q[0]&~live).bit_count(),q[0].bit_count(),q))
        for mask,dotted in group:
            live|=mask
            for _ in range(items.pop((mask,dotted))):
                yield mask,dotted,None,live.bit_count()
        live&=~(1<<j)
        yield 0,False,j,live.bit_count()
    check(not items,"unexpected factor")


def top(data,dots,order=None,limit=None):
    h=len(data.axes)
    check(order is None or sorted(order)==list(range(h)),"order must be a permutation")
    check(all(i in data.label for i in dots),"unknown edge")
    check(data.rank>=0 and all(0<=r<1<<h for r in data.factors),"bad coordinates")
    if 0 in data.factors:
        return set(),0,0
    inputs=chain(((x,False) for x in data.factors),((data.label[i],True) for i in dots))
    table={(0,0,0,0)}
    peak=1
    width=0
    for m,dotted,j,active in plan(inputs,h,order):
        if j is None:
            table=times(table,m,dotted)
        else:
            shift=2*j
            table={(t-(3<<shift),a,b,c) for t,a,b,c in table if ((t>>shift)&3)==3}
        peak=max(peak,len(table))
        width=max(width,active)
        if limit is not None and peak>limit:
            raise Frontier("term cap, no conclusion")
        if not table:
            break
    check(all(t==0 for t,a,b,c in table),"unreleased coordinate")
    return {(a,b,c)for t,a,b,c in table},peak,width


def recover(raw,rank):
    out=set()
    for i,j,k in raw:
        check(k>=rank and i%2==0 and j%2==0 and (k-rank)%2==0,"bad square or missing power")
        out.add((i//2,j//2,(k-rank)//2))
    return out


def polynomial(data,dots=(),order=None,limit=None):
    m=tuple(dots)
    q,peak,width=top(data,m,order,limit)
    f=recover(q,data.rank)
    check(all(2*(a+2*b+3*c)==2*len(m)-data.degree2 for a,b,c in f),"bad grading")
    return dict(free=len(data.axes),rank=data.rank,twice_budget=data.degree2,
                dots=list(m),width=width,peak=peak,coefficient=sorted(q),
                sdp=sorted(f),origin=int((0,0,0) in f))


def rebase(data,preferred):
    """Greedy basis, allowing the caller to start with any real edges."""
    piv={}
    axes=[]
    def convert(m):
        z=0
        while m and m.bit_length() in piv:
            v,b=piv[m.bit_length()]
            m,z=m^v,z^b
        return m,z
    for e in chain(preferred,data.label):
        x,y=convert(data.label[e])
        if x:
            piv[x.bit_length()]=x,y^(1<<len(axes))
            axes.append(e)
    check(len(axes)==len(data.axes),"invisible axis")
    def coord(m):
        x,y=convert(m)
        check(not x,"short basis")
        return y
    labels={e:coord(m) for e,m in data.label.items()}
    check(all(labels[e]==1<<i for i,e in enumerate(axes)),"wrong basis")
    return System(tuple(axes),labels,tuple(map(coord,data.factors)),data.disks)


def origin(data,limit=None):
    """Smallest unpinned nonzero reading on s=d=0,p=1; compare its degree."""
    from moments import weights,total_degree,digits
    h=len(data.axes)
    check(all(data.label[e]==1<<i for i,e in enumerate(data.axes)),"physical axes")
    base=dict(axes=list(data.axes),rank=data.rank,twice_budget=data.degree2)
    if 0 in data.factors:
        return dict(base,status="forced_zero")
    # Reserve the two low bits for a zero additive constant.
    w=weights([m<<2 for m in data.factors],limit)
    if not w:
        return dict(base,status="zero_function")
    check(set(w.values())=={1} and data.degree2%2==0,"bad weights")
    a=min(w,key=lambda t:(-total_degree(t),t))
    powers=digits(a,h)
    dots=tuple(e for e,d in zip(data.axes,powers,strict=True) for _ in range(3-d))
    D=data.degree2//2
    u=len(dots)
    q,r=divmod(u-D,3)
    check(r==0 and q>=0,"not a graded foam")
    return dict(base,terms=len(w),degree=sum(powers),powers=powers,
                minimum=u,defect=q,dots=list(dots),
                status="one" if q==0 else "too_few")


def join(a,b,tr,ports):
    """Splice matching stars. Keep all factors, deduct 2 from effective R."""
    from graft import rref
    h=len(a.axes)
    ports=tuple(ports)
    check(len(ports)==3 and set(a.label)&set(tr.values())=={tr[e] for e in ports}
          and len(set(tr.values()))==len(tr)==len(b.label),"port overlap")
    for block,ids in ((a,[tr[e] for e in ports]),(b,ports)):
        i,j,k=[block.label[e] for e in ids]
        check(i and j and i!=j and i^j==k,"bad star")
    free,coord=rref([a.label[tr[e]]^(b.label[e]<<h) for e in ports],h+len(b.axes))
    check(len(free)==h+len(b.axes)-2,"star rank")
    lab={e:coord(m) for e,m in a.label.items()}
    for e,m in b.label.items():
        check(lab.setdefault(tr[e],coord(m<<h))==coord(m<<h),"seam")
    rows=tuple(map(coord,a.factors))+tuple(coord(x<<h) for x in b.factors)
    # The resulting coordinates are a subset of the old physical axes.
    axes=a.axes+tuple(tr[e] for e in b.axes)
    data=System(tuple(axes[i] for i in free),lab,rows,a.disks+b.disks-2)
    check(all(lab[e]==1<<i for i,e in enumerate(data.axes)),"bad splice coordinates")
    return data


def strip(k,w,compressed=True):
    """The families in reach.md and tangent.md. Marks may be on the connectors."""
    from span import base,splice_maps
    from reach import parts,tail
    a,b=parts()[k],parts()["Y"]
    def hub(bit):
        check(bit in (0,1),"bit")
        return system(base(2),base(5+5*bit))
    blocks=[hub(i) for i in range(2)]
    out=system(a,a)
    for bit,tr in zip(w,splice_maps(len(w)),strict=True):
        check(bit in (0,1),"bit")
        out=join(out,blocks[bit],tr,(2,5,0))
        if compressed:
            i,j,l=(out.label[tr[e]]for e in (2,5,0))
            check(Counter(out.factors[-12:])==Counter({i:4,j:4,l:4}),"bad block law")
            check(all(x in out.factors[:-12]for x in (i,j,l)),"port not screened")
            out=System(out.axes,out.label,out.factors[:-12],out.disks-4)
    return join(out,system(b,b),tail(len(w)),(4,8,0))


def sample(branch):
    from pathlib import Path
    d=json.loads((Path(__file__).parent/"checks"/"panel30.json").read_bytes())
    a,b=(movie(d["net"],d["film"],s) for s in (None,d["rotation"]))
    return system(a,a if branch=="same" else b)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--left",choices=("same","turn"),default="turn")
    p.add_argument("--dots",type=int,nargs="*",default=[39])
    a=p.parse_args()
    d=sample(a.left)
    print(json.dumps(dict(probe=polynomial(d,a.dots),construction=origin(d))))
