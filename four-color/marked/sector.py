"""Degree-zero binary sphere sectors for the visible-factor movie model.

No coloring input. One pass over binary projections, never over their lifts.
Coordinates of repeated physical edges are shared. This version is an exact
finite algorithm, not a uniform nonvanishing argument.
"""
from __future__ import annotations
from collections import Counter
from dataclasses import dataclass
from functools import reduce
from operator import xor
import json,argparse
from foam import check
from moments import Frontier
from residue import sample,strip


def dot(x,y):
    return (x&y).bit_count()&1


def relation(thin):
    """Reduce linear forms modulo the thin rows. Also return their parity."""
    piv={}
    def rem(v):
        a=0
        for i in sorted(piv,reverse=True):
            if v>>i&1:
                w,b=piv[i]
                v,a=v^w,a^b
        return v,a
    for x in thin:
        v,a=rem(x)
        if v:
            piv[v.bit_length()-1]=v,1^a
        elif not a:
            return None
    return len(piv),rem


@dataclass(frozen=True)
class Sector:
    projection:int
    thin:int
    rank:int
    genus:int
    move:dict   # actual edge -> one component bit. Thin edges -> 0.
    need:int    # requested parities
    components:int

    def accepts(self,dots):
        if self.genus:
            return False
        state=0
        for edge in dots:
            q=self.move[edge]
            if not q:
                return False
            state^=q
        return state==self.need


def sector(t,B):
    h=len(t.axes)
    rows=Counter(t.factors)
    thin=[r for r in rows if not dot(r,B)]
    q=sum(rows[r] for r in thin)
    sol=relation(thin)
    if sol is None:
        return None
    r,rem=sol
    c=h-r
    k2=t.disks-q
    check(k2%2==0 and k2<=2*c,"not closed orientable components")
    g=c-k2//2
    blocks={}
    for x,n in rows.items():
        w,_=rem(x)
        if w:
            blocks.setdefault(w,Counter())[x]=n
    check(len(blocks)==c and c>0,"components not independent or not visible")
    names={w:1<<i for i,w in enumerate(sorted(blocks))}
    move={e:names.get(rem(m)[0],0) for e,m in t.label.items()}
    check(all(bool(move[e])==bool(dot(B,v)) for e,v in t.label.items()),"bad projection")
    need=0
    for w,items in blocks.items():
        n=sum(items.values())
        join=reduce(xor,(x for x,z in items.items() if z&1),0)
        zero,b=rem(join)
        check(n%2==0 and zero==0,"odd change of Euler numerator")
        if (1+n//2+b)&1:
            need|=names[w]
    return Sector(B,q,r,g,move,need,c)


def sectors(t,limit=None):
    if 0 in t.factors:
        return
    if limit is not None and (1<<len(t.axes))-1>limit:
        raise Frontier("binary projection cap, no conclusion")
    for b in range(1,1<<len(t.axes)):
        z=sector(t,b)
        if z is not None:
            yield z


def double(a,limit=None):
    """Only spherical sectors of a self-double. No affine lift calculation."""
    h=a.seeds
    if limit is not None and (1<<h)-1>limit:
        raise Frontier("binary projection cap, no conclusion")
    if not all(a.factors):
        return
    from graft import rref
    for b in range(1,1<<h):
        thin=[r for r in a.factors if not dot(r,b)]
        if len(thin)>=h:
            continue
        free,rem=rref(thin,h)
        if len(free)!=h-len(thin):
            continue
        counts=Counter(rem(r) for r in a.factors if dot(r,b))
        masks={w:1<<i for i,w in enumerate(sorted(counts))}
        check(len(counts)==len(free) and 0 not in counts,"residual classes")
        move={e:masks.get(rem(x),0)for e,x in a.labels.items()}
        need=sum(masks[w] for w,r in counts.items() if not r%2)
        yield Sector(b,2*len(thin),len(thin),0,move,need,len(free))


def score(rows,dots):
    return sum(r.accepts(dots)for r in rows)&1


def pack(rows):
    """One parity state per component subset. No individual colorings."""
    blocks=[]
    n=initial=accept=0
    for r in rows:
        mask=(1<<(1<<r.components))-1
        blocks.append((r,n,mask))
        initial|=1<<n
        accept|=1<<(n+r.need)
        n+=1<<r.components
    return blocks,initial,accept,n


def step(blocks,vector,edge):
    out=0
    for r,n,mask in blocks:
        u=r.move[edge]
        if not u:
            continue
        data=(vector>>n)&mask
        lo=mask//((1<<u)+1)
        bits=((data&lo)<<u)|((data&~lo)>>u)
        out|=bits<<n
    return out


def choose(t,cap=None,states=None,edges=None,rows=None):
    """Column space of all responses at exactly j dots, starting at j=0."""
    if t.degree2<0 or t.degree2%2:
        return dict(status="degree")
    D=t.degree2//2
    allowed=tuple(t.axes if edges is None else edges)
    check(all(e in t.label for e in allowed),"outside the edge set")
    active=[]
    size=0
    for r in (sectors(t,cap) if rows is None else rows):
        if r.genus or r.need.bit_count()>D or (r.need.bit_count()-D)%2:
            continue
        size+=1<<r.components
        if states is not None and size>states:
            raise Frontier("component subset cap, no conclusion")
        active.append(r)
    blocks,start,end,n=pack(active)
    basis=[(start,())] if start else []
    dims=[len(basis)]
    for _ in range(D):
        piv={}
        nxt=[]
        for z,q in basis:
            for e in allowed:
                v=y=step(blocks,z,e)
                while y and y.bit_length() in piv:
                    y^=piv[y.bit_length()]
                if y:
                    piv[y.bit_length()]=y
                    nxt.append((v,q+(e,)))  # retain the actual column, not its reduction
        basis=nxt
        dims.append(len(basis))
        if not basis:
            break
    out=dict(degree=D,sectors=len(active),bits=n,dimensions=dims)
    for z,q in basis:
        if dot(z,end):
            check(score(active,q)==1,"lost witness")
            return dict(out,status="one",dots=list(q))
    return dict(out,status="dark")


def signature(t,r):
    """Each component as a binary column on the physical axes."""
    v=tuple(sum(1<<i for i,e in enumerate(t.axes) if r.move[e]==1<<j)
            for j in range(r.components))
    check(reduce(xor,v,0)==r.projection,"component sum")
    check(all(sum(1<<i for i,b in enumerate(v)if dot(b,q))==r.move[e]
              for e,q in t.label.items()),"component incidence")
    return v


def matrix(t,rows=None):
    """D=2. XOR complete Gram blocks or a single symmetric cross term."""
    check(t.degree2==4,"pair degree only")
    mat=[0]*len(t.axes)
    def outer(a,b):
        for i in range(len(mat)):
            if a>>i&1:
                mat[i]^=b
    for r in (sectors(t) if rows is None else rows):
        if r.genus:
            continue
        v=signature(t,r)
        if not r.need:
            for x in v:
                outer(x,x)
        elif r.need.bit_count()==2:
            a,b=[x for i,x in enumerate(v)if r.need>>i&1]
            outer(a,b)
            outer(b,a)
    return tuple(mat)


def pair(mat,t,e,f):
    return dot(t.label[f],reduce(xor,(v for i,v in enumerate(mat)if t.label[e]>>i&1),0))


def report(t):
    items=list(sectors(t))
    r=choose(t,rows=items)
    summary=[dict(B=s.projection,q=s.thin,rank=s.rank,genus=s.genus,
                  components=signature(t,s),odd=s.need)for s in items]
    return dict(axes=t.axes,rows=summary,construction=r,
                matrix=matrix(t,items) if t.degree2==4 else None)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case",choices=("same","turn","C","S","D"),nargs="?",default="turn")
    p=parser.parse_args()
    data=sample(p.case) if len(p.case)>1 else strip(p.case,())
    print(json.dumps(report(data),indent=2))
