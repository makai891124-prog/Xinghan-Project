"""Recover all alignments of two spherical maps up to one global reflection.
A frame is chosen from incidence and cyclic order. No trusted physical edge
number, coordinate, chirality, hidden movie or probe result is used.
"""
from __future__ import annotations
from collections import defaultdict
from dataclasses import dataclass
from foam import faces,check


@dataclass(frozen=True)
class Map:
    parity: int
    edge: dict
    vertex: dict


def links(g):
    fs=faces(g)
    at,around=defaultdict(list),defaultdict(list)
    for i,t in enumerate(g):
        for e in t:
            at[e].append(i)
    for f in fs:
        for e in f:
            around[e].append(len(f))
    shape={e:tuple(sorted(s)) for e,s in around.items()}
    key=tuple(tuple(sorted(shape[e] for e in t)) for t in g)
    return at,shape,key


def extend(g,h,u,v,e,f,parity,left,right):
    a,b={},{}
    x,z={},{}
    stack=[(u,v,e,f)]
    while stack:
        i,k,t,y=stack.pop()
        if i in x:
            if x[i]!=k or a.get(t)!=y:
                return None
            continue
        if k in z:
            return None
        x[i]=k
        z[k]=i
        for j in range(3):
            p=g[i][(g[i].index(t)+j)%3]
            q=h[k][(h[k].index(y)+j*parity)%3]
            if a.get(p,q)!=q or b.get(q,p)!=p:
                return None
            a[p]=q
            b[q]=p
            stack.append((sum(left[p])-i,sum(right[q])-k,p,q))
    check(len(x)==len(z)==len(g) and len(a)==len(left)==len(right),"partial frame")
    return Map(parity,a,x)


def alignments(g,h,mirrors=True):
    """Yield reference-to-observed maps. An absent map means no match.
    A nontrivial symmetry is returned as multiple possibilities, never silently resolved.
    """
    if len(g)!=len(h) or not g:
        return
    left,edge,old=links(g)
    right,seen,new=links(h)
    group=defaultdict(list)
    for v,t in enumerate(new):
        group[t].append(v)
    # A rare star is a speed-up only. Exhaust all its legal images.
    i=min(range(len(g)),key=lambda j:(len(group[old[j]]),-len(set(old[j])),j))
    e=g[i][0]
    for k in group[old[i]]:
        for f in h[k]:
            if edge[e]!=seen[f]:
                continue
            for parity in ((1,-1) if mirrors else (1,)):
                r=extend(g,h,i,k,e,f,parity,left,right)
                if r is not None:
                    yield r


def renamed(g,sigma,permutation,turns,reflection):
    check(sorted(permutation)==list(range(len(g))) and len(turns)==len(g),"vertex relabeling")
    out=[]
    for i in permutation:
        t=g[i]
        out.append(tuple(sigma[t[(turns[i]+(-j if reflection else j))%3]] for j in range(3)))
    faces(out)
    return tuple(out)
