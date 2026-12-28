"""Exact one-contact responses. No compatible coloring is given or enumerated.

Each input has an ordered boundary star (x,y,z), normalized to (1,w,w^2).
At a vertex splice pair it with (x',z',y'). At an edge splice pair x with x'.
Both movies and the actual boundary edge names are kept fixed.
"""
from __future__ import annotations
from dataclasses import dataclass, replace
from pathlib import Path
import json
from itertools import product
from foam import check
from moments import coordinates, digits, movie, TIMES, total_degree, weights

DIR = Path(__file__).parent/"checks"
ORDER = ("N","0","1A","1B","1C","1*","2A","2B","2C","2*","3")
LETTERS = "-ABC"


@dataclass
class Readout:
    degree: int
    minimum: int | None
    kind: str
    # For k unused places give witnesses for enough distinct nonzero amplitudes.
    examples: dict[int,dict[int,list[int]]]


def summarize(left, right):
    """The first vertex is the anchor. Use the leading coefficients, not traces alone."""
    check(left.net[0]==right.net[0], "inconsistent anchor")
    keys, labels, rows, d2 = coordinates(left,right)
    check(d2%2==0, "require integral budget")
    d = d2//2
    p = weights(rows)
    if not p:
        return Readout(d,None,"N",{})
    n = len(keys)-2
    check([labels[e] for e in left.net[0]]==[1,2,3], "root normalization")
    h = max(map(total_degree,p))
    m = 3*n-h
    level = d-m
    leading = {}
    for i,a in sorted(p.items()):
        if total_degree(i)==h:
            dots = [e for e,v in zip(keys[2:],digits(i,n)) for _ in range(3-v)]
            check(len(dots)==m and a in (1,2,3), "top coefficient")
            leading.setdefault(a,dots)
    check(level<=3 and (level!=3 or set(leading)=={1}), "negative degree test")
    if level<0 or (level==0 and set(leading)=={1}):
        return Readout(d,m,"N",{})
    label = str(level)
    if level in (1,2):
        label += LETTERS[next(iter(leading))] if len(leading)==1 else "*"
    sample = {level:leading}
    for k in reversed(range(level)):
        a,old = next(iter(sample[k+1].items()))
        sample[k] = {TIMES[a][b]:old+[e] for b,e in enumerate(left.net[0],1)}
    return Readout(d,m,label,sample)


def capacity(kind):
    return -1 if kind=="N" else int(kind[0])


def edge_capacity(kind):
    """Edge x. For y or z, first rotate the ordered star."""
    return dict(zip(ORDER,(-1,0,0,1,1,1,1,2,2,2,2),strict=True))[kind]


def possible(u,v,vertex=True):
    """Constant-size decision, using only two summaries."""
    if not vertex:
        return edge_capacity(u)+edge_capacity(v)>=2
    k = capacity(u)+capacity(v)
    if k!=3:
        return k>3
    if "3" in (u,v):
        return True
    return "*" in (u[1],v[1]) or u[1]!=v[1]


def choose(a,b,vertex=True):
    """Return actual marks on both uncut inputs. Empty lists are legitimate."""
    cost = 3 if vertex else 2
    for k in range(cost+1):
        for r,p in a.examples.get(k,{}).items():
            for s,q in b.examples.get(cost-k,{}).items():
                good = (r!=s) if vertex else (r!=1 and s!=1)
                if good:
                    check(len(p)+len(q)==a.degree+b.degree-cost, "wrong dot cost")
                    return dict(left=p,right=q,unused=[k,cost-k],values=[r,s])
    return None


def blocks():
    """Eleven rooted self-doubles on one physical graph, without pre-existing dots."""
    src = json.loads((DIR/"contact-input.json").read_bytes())
    g = tuple(map(tuple,src["graph"]))
    for r in src["items"]:
        check(sorted(r["order"])==list(range(len(g))), "missing star")
        # Reordering vertices does not change any edge, port or rotation.
        shuffled = tuple(g[i] for i in r["order"])
        obj = replace(movie(shuffled,r["film"]),net=g)
        yield r["origin"],obj,summarize(obj,obj)


def study():
    all_blocks = list(blocks())
    check(tuple(c.kind for _,_,c in all_blocks)==ORDER, "wrong example")
    rows = []
    for origin,o,c in all_blocks:
        check(o.net==all_blocks[0][1].net,"different graph or different root")
        edge = edge_capacity(c.kind)
        seen = max((k for k,h in c.examples.items() if set(h)-{1}),default=-1)
        check(seen==edge,"edge capacity")
        rows.append(dict(origin=origin,kind=c.kind,degree=c.degree,minimum=c.minimum,edge=edge))
    records = {}
    for title,vertex in [("vertex",True),("edge",False)]:
        grid,tests = [],[]
        for _,_,a in all_blocks:
            line = ""
            for _,_,b in all_blocks:
                receipt = choose(a,b,vertex)
                check(possible(a.kind,b.kind,vertex)==(receipt is not None),
                      "table and construction disagree")
                line += "1" if receipt else "0"
                tests.append(dict(pair=[a.kind,b.kind],marks=receipt))
            grid.append(line)
        check(len(set(grid))==(11 if vertex else 4),"not all distinguishable")
        check(grid==["".join(row[i] for row in grid) for i in range(11)],"not symmetric")
        records[title]=dict(grid=grid,tests=tests)
    return dict(root=all_blocks[0][1].net[0],types=rows,**records)


if __name__=="__main__":
    x = study()
    for kind in ("vertex","edge"):
        m=x[kind]["grid"]
        print(kind, "classes",len(set(m)), "hits",sum(r.count("1") for r in m))
        for name,row in zip(ORDER,m):
            print(name,row)
