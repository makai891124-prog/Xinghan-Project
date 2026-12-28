"""Independent cell reconstruction, geometry and query audit for echo.py.
The polynomial calculation below never supplies the competing reader with
a coloring. The two labels are compared up to one global permutation.
"""
from __future__ import annotations
import argparse
from collections import Counter
from dataclasses import replace
from itertools import product, combinations, combinations_with_replacement as pairs
import ast
import json
import re
from random import Random

from compass import alignments, renamed, links
from echo import (POLE, REF, MODES, COMMON, network, make, physical, bound, schedule,
                  interchange, tap, known)
from check_span import geometry, orient_first, glued, raw, section, cleared
from span import base, DIR, legal, unit
from moments import orient
from foam import check


def assembly(w,move):
    """Transport both core films first. Then sew actual disks and seam data."""
    a=base(40)
    core=a.net
    check(sorted(move)==list(range(36)),"name permutation")
    moved=Counter(orient(tuple(move[i] for i in t)) for t in core)
    check(any(moved==Counter(orient(t[::s]) for t in core) for s in (1,-1)),
          "not a spherical symmetry")
    a=replace(a,labels={e:a.labels[q] for e,q in enumerate(move)},
              transform={e:q for e,q in enumerate(move)})
    p=section(a,a)
    cut=(8,4,0)
    for b in w:
        q=section(base(2),base(5+5*b))
        o,trans=glued(orient_first(p,cut),q,True)
        rank={e:i for i,e in enumerate(sorted(o.sides[0].edge))}
        p=replace(o,net=tuple(tuple(rank[e] for e in t) for t in o.net),
                  sides=tuple(replace(s,edge={rank[e]:f for e,f in s.edge.items()}) for s in o.sides))
        cut=tuple(rank[trans[e]] for e in (4,6,9))
    return p


def normalize(c):
    key={c[j]:i for i,j in enumerate((4,0,8))}
    check(len(key)==3,"color frame")
    return tuple(key[c[e]] for e in range(len(c)))


def audit(mode,w):
    m=len(w)
    p=assembly(w,POLE if mode=="P" else tuple(range(36)))
    g=network(m)
    geometry(p.net)
    check(Counter(map(orient,p.net))==Counter(map(orient,g)),"planar incidence")
    terms=raw(p)
    check(len(terms)==12 and all(sum(h)==2 for c,h in terms),"degree or multiplicity")
    n=36+12*m
    r=make(mode,w)
    lit=0
    for a,b in pairs(range(n),2):
        v=cleared(terms,[a,b])
        check(v==r.bit(a,b)==r.bit(b,a),"independent evaluation")
        lit+=v
    for a,b,c in g:
        check(all(r.bit(i,i)==r.bit(j,k)==(r.bit(j,j)^r.bit(k,k))
                  for i,j,k in ((a,b,c),(b,c,a),(c,a,b))),"corner")
    check(r.bit(*COMMON)==1 and all(r.bit(j,j)==int(mode=="P") for j in (4,8)),"core")
    check({normalize(c) for c,h in terms}=={normalize(r.color(k)) for k in (0,1)},"orbits")
    for k in (0,1):
        color=r.color(k)
        check(legal(g,color) and tuple(int(color[tap(i)]==color[8]) for i in range(1,m+1))==w,
              "compatible coloring")
    for i,j in product(range(m+2),repeat=2):
        if mode=="P" or (i==0 and 1<=j<=m):
            a,b,s=physical(mode,m,i,j)
            check((r.bit(a,b)^s)==(known(w,i)^known(w,j)),"physical signs")
    return dict(mode=mode,word="".join(map(str,w)),pairs=n*(n+1)//2,ones=lit)


def trial(mode,w,e,flex,flips):
    r=make(mode,w)
    ix=iter(range(1,bound(mode,len(w),e,flex)+1))
    def reply(a,b):
        return r.bit(a,b)^int(next(ix) in flips)
    z,q=interchange(mode,len(w),e,reply,flex)
    check(z==w and len(q)<=bound(mode,len(w),e,flex),"wrong word or budget")
    if not flex:
        check(len(q)==bound(mode,len(w),e,False),"nonminimal size")
    return len(q)


def campaigns():
    counts=Counter()
    for m in range(8):
        for mode in MODES:
            peak=0
            for w in product((0,1),repeat=m):
                for flex in (False,True):
                    steps=trial(mode,w,1,flex,())
                    counts["one"]+=1
                    for j in range(1,steps+1):
                        size=trial(mode,w,1,flex,(j,))
                        counts["one"]+=1
                        if flex:
                            peak=max(peak,size,steps)
            check(peak==bound(mode,m,1,True),"short optimum")
    for m in range(6):
        for e in (0,2,3):
            for mode in MODES:
                for w in {(0,)*m,tuple(i%2 for i in range(m))}:
                    q=len(schedule(mode,m,e))
                    for j in range(e+1):
                        for err in combinations(range(1,q+1),j):
                            trial(mode,w,e,False,err)
                            counts["batch"]+=1
            # All finite differences against zero, since the replies are affine.
            if m:
                for mode in MODES:
                    gaps=[sum(known(v,i)^known(v,j) for i,j in schedule(mode,m,e))
                          for v in product((0,1),repeat=m) if any(v)]
                    check(min(gaps)>=2*e+1,"fixed minimum distance")
                    counts["differences"]+=len(gaps)
    large=[]
    w=tuple((i.bit_count()%2) for i in range(2026))
    for mode in MODES:
        r=make(mode,w)
        g=network(len(w))
        check(r.bit(*COMMON)==1 and all(legal(g,r.color(k)) for k in (0,1)),"long graph")
        for flex in (True,False):
            steps=trial(mode,w,1,flex,(1007,))
            large.append([mode,flex,steps,bound(mode,len(w),1,flex)])
    return dict(tests=dict(counts),large=large)


def frames():
    rng=Random(1547)
    rows=[]
    for n in (0,1,2,3,4,8,41):
        g=network(n)
        size=36+12*n
        key=links(g)[2]
        markers=key.count(((4,5),(4,7),(5,7)))
        expected=(16,2,1)[min(2,n)]
        check(markers==(0,2,1)[min(2,n)],"landmark count")
        for mirror in (False,True):
            v=rng.sample(range(len(g)),len(g))
            a=rng.sample(range(3*size,4*size),size)
            h=renamed(g,a,v,[rng.randrange(3) for _ in g],mirror)
            choices=list(alignments(g,h))
            check(len(choices)==expected and sum(
                f.parity==(-1 if mirror else 1) and all(f.edge[i]==a[i] for i in range(size))
                for f in choices)==1,"missed alignment")
        rows.append([n,markers,expected])
    a=base(40)
    check(any(p.parity==1 and tuple(p.edge[i] for i in range(36))==POLE
              for p in alignments(a.net,a.net)),"pole")
    check(all(POLE[POLE[i]]==i for i in range(36)),"order")
    t=(DIR.parent.parent/"Lean"/"FifteenEchoCore.lean").read_text("utf8")
    entries,=re.findall(r"\((\[\d+,[\d,\s]+\]) : List Core\)",t)
    check(tuple(ast.literal_eval(entries))==POLE and REF==(8,4,0),"Lean frame")
    return rows


def ui_data():
    use=(0,2,4,8,19,22)
    return dict(core=use,modes={b:[[make(b,()).bit(i,j) for j in use] for i in use] for b in MODES},
                arms=[[REF[i-1] for i in unit(b)] for b in (0,1)])


def suite():
    rows=[audit(b,w) for n in range(5) for w in product((0,1),repeat=n) for b in MODES]
    return dict(rows=rows,total=sum(v["pairs"] for v in rows),frames=frames(),**campaigns())


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true",help="refresh local test data")
    args=parser.parse_args()
    report=suite()
    file=DIR/"echo.json"
    if args.write:
        file.write_bytes((json.dumps(report,indent=2)+"\n").encode())
    else:
        html=(DIR.parent/"echo.html").read_text("utf8")
        data=html.split('<script id="data" type="application/json">',1)[1].split("</script>",1)[0]
        check(json.loads(data)==json.loads(json.dumps(ui_data())),"interactive input drift")
    check(json.loads(file.read_bytes())==report,"evidence changed")
    print("PASS",len(report["rows"]),"web pairs,",report["total"],"cells,",report["tests"])
