"""Reassemble the actual spherical webs. Audit all unordered pairs by the
closed-surface formula, compare with the four-coordinate reader and check the
optional replacement of dot marks by physical patches. CPython standard library.
"""
from __future__ import annotations
import argparse
import ast
import json
import re
from collections import Counter
from dataclasses import replace
from itertools import combinations, combinations_with_replacement as pairs, product

from check_contact import glued
from check_moments import section, raw, cleared
from contact import blocks
from foam import check, faces, reductions
from moments import coordinates, movie, orient
from span import (base, graph, reader, columns, choose, legal, row_from_four,
                  DIR, BASIS, PROBES, FRESH, limits)


def orient_first(piece,star):
    first,=[s for s in piece.net if orient(s)==orient(star)]
    return replace(piece,net=(star,)+tuple(t for t in piece.net if t!=first))


def fill(word,which=40):
    """Assemble actual disks, seams and vertices, independently of span.graph."""
    p=section(base(which),base(which))
    cut=p.net[0]
    for b in word:
        q=section(base(2),base(5+5*b))
        o,m=glued(orient_first(p,cut),q,True)
        # Renumber by the order of the surviving edge names, closing gaps.
        rank={e:i for i,e in enumerate(sorted(o.sides[0].edge))}
        p=replace(o,net=tuple(tuple(rank[e] for e in t) for t in o.net),
                  sides=tuple(replace(s,edge={rank[e]:f for e,f in s.edge.items()}) for s in o.sides))
        cut=tuple(rank[m[e]] for e in (4,6,9))
    return p


def geometry(g,simple=True):
    f=faces(g)
    check(all(len(set(t))==len(t) for t in f),"bridge")
    ends={}
    for i,t in enumerate(g):
        for e in t:
            ends.setdefault(e,[]).append(i)
    if simple:
        check(len(set(map(tuple,ends.values())))==len(ends),"parallel edges")


def part(size):
    """Root of the same type as the previous study, plus two smaller versions."""
    if size==24:
        _,m,c=next(p for p in blocks() if p[0]==8)
        check(c.kind=="2A","reference part")
        return section(m,m)
    g=((0,3,4),(0,2,1),(5,4,3),(5,1,2))
    if size==6:
        g=g[:2]+g[3:]+((5,6,8),(4,7,6),(3,8,7))
    else:
        check(size==4,"patch size")
    stage=g
    steps=[]
    for i in ((6,5,0) if size==6 else (5,0)):
        s,stage=next((s,t) for s,t in reductions(stage)
                     if s[1]==i and s[0]==("tri" if i==6 else "zip"))
        steps.append(s)
    m=movie(g,steps)
    return orient_first(section(m,m),(0,2,1))


def install(p,q,e):
    t=next(t for t in p.net if e in t)
    i=t.index(e)
    return glued(orient_first(p,t[i:]+t[:i]),q,True)[0]


def audited(w,which=40):
    p=fill(w,which)
    g=graph(len(w))
    check(Counter(map(orient,p.net))==Counter(map(orient,g)),"gluing order")
    geometry(p.net)
    terms=raw(p)
    check(len(terms)==12,"expected two orbits")
    E=36+12*len(w)
    check(set(p.sides[0].edge)==set(range(E)),"names")
    check(all(sum(x)==2 for c,x in terms),"wrong geometric degree")
    M=[[0]*E for _ in range(E)]
    r=reader(w,which)
    total=0
    for i,j in pairs(range(E),2):
        ans=cleared(terms,[i,j])
        M[i][j]=M[j][i]=ans
        check(ans==r.bit(i,j)==r.bit(j,i),"original two-dot evaluation")
        total+=ans
    check(sum(M[i][i] for i in range(E))==12,"wrong diagonal")
    check(total==236+112*len(w),"total")
    check(all(all(a^b^d==0 for a,b,d in zip(*(M[i] for i in t))) for t in g),"column parity")
    check(all(M[i][j]==M[k][k] for i,j,k in g),"corner")
    if which==119:
        return p,M
    check(M[18][18]==1 and tuple(M[18][40::12])==w,"extraction")
    G=columns(lambda i,j:M[i][j],range(E))
    R=[s[0] for s in G]
    check(len(R)==9,"nine types")
    H=choose(lambda i,j:M[i][j],R)
    check(len(H)==6,"six lines")
    for i,j,k in combinations(R,3):
        cover=all(M[i][e] | M[j][e] | M[k][e] for e in range(E))
        check(cover==((i,j,k) in H),"cover equivalence")
    for i in R:
        check(any(not any(M[i][e] for e in t) for t in ((8,5,12),(29,18,19),(31,25,24))),
              "no all-dark first port")
    for f in H:
        check(legal(g,r.paint(f)),"triplet decoding")
    for i,j in pairs(range(E),2):
        check(row_from_four(tuple(M[i][k] for k in BASIS),tuple(M[j][k] for k in BASIS))==M[i][j],
              "rank reconstruction")
    # Side data are used only after reconstruction.
    candidates={tuple(c[i]+1 for i in range(E)) for c,wgt in terms if
                tuple(c[i] for i in (4,0,8))==(0,1,2)}
    check(len(candidates)==2 and {r.paint(t) for t in PROBES}==candidates,"both histories")
    return p,M


def compare(A,B,g,strict):
    E=len(A)
    diff=[(i,j) for i,j in pairs(range(E),2) if A[i][j]!=B[i][j]]
    check(all(A[i][i]==B[i][i] and any(A[i])==any(B[i]) for i in range(E)),"single opening")
    rings=faces(g)
    changed=sum(any(i in ring and j in ring for ring in rings) for i,j in diff)
    rows=sum(sum(a)!=sum(b) for a,b in zip(A,B))
    if strict:
        check(changed==0 and rows==0,"visible locally")
        check(all(i<36<=j and (j-36)%12 in (4,7,8,9) and A[i][i] for i,j in diff),
              "outside switch rectangle")
    return dict(cells=len(diff),cofacial=changed,row_counts=rows)


def checks_lean():
    """Cross-check the finite input data with the modules used in the proof."""
    def code(name):
        return (DIR.parent.parent/"Lean"/("FifteenSpan"+name+".lean")).read_text("utf8")
    t,h,k=code("Trace"),code("Link"),code("Graph")
    masks,=re.findall(r"def coeff[^\n]+\n  (\[[0-9,]+\])",t)
    factors,=re.findall(r"def factors .+? := (\[[0-9,]+\])",t)
    keys,lab,rows,d2=coordinates(base(40),base(40))
    check(keys==[4,0,27,18] and d2==4 and ast.literal_eval(masks)==[lab[i] for i in range(36)]
          and ast.literal_eval(factors)*2==rows,"Lean central data")
    for j in (0,1):
        def nums(name):
            line,=re.findall("def "+name+r"[^\n]+\n  if b then ([^\n]+)",h)
            return ast.literal_eval(line.split(" else ")[1-j])
        keys,lab,rows,d2=coordinates(base(2),base(5+5*j))
        check(keys==[2,0] and d2==6 and nums("codes")==[lab[i] for i in range(15)] and
              nums("motor")==rows,"Lean segment data")
    x=ast.literal_eval(k.split("def base23 : List (Star Core) :=",1)[1].split("def inside",1)[0].strip())
    check(tuple(x)==base(40).net[1:] and str(list(FRESH)).replace(" ","") in h,"Lean positions")
    # Resolve all the ordered triples in the eight-vertex middle section and final star.
    data=k.split("def ring ",1)[1].split("def corePart",1)[0]
    z=list(zip(("x .z","x .a","x .b"),(2,5,0)))
    labels=dict(z+[("t "+str(i),j) for i,j in enumerate(FRESH)])
    stars=re.findall(r"\(((?:t \d+|x \.[zab])(?:,(?:t \d+|x \.[zab])){2})\)",data)
    source=[tuple(labels[q] for q in s.split(",")) for s in stars]
    check(source==[base(2).net[i] for i in (1,2,3,4,5,7,8,9,6)],"Lean ring")
    rim=code("Boundary").split("def rim : List Core :=",1)[1].split("def Outer",1)[0]
    check([tuple(ast.literal_eval(s.strip())) for s in rim.split("++")]==
          [s for s in faces(graph(0)) if set(s)&{0,4,8}],"Lean exit faces")


def lab():
    checks_lean()
    p0,A=audited((),119)
    _,B=audited(())
    early=compare(A,B,p0.net,False)
    check(early["cells"]==204 and (A[4][28],B[4][28])==(1,0),"first instance")
    total=0
    rows=[]
    swaps=0
    bare_tests=0
    panels=[]
    patches={size:part(size) for size in (4,6,24)}
    for n in range(6):
        states=list(product((0,1),repeat=n)) if n<=3 else [(0,)*n,(0,)*(n-1)+(1,)]
        seen={}
        for w in states:
            p,M=audited(w)
            E=len(M)
            total+=E*(E+1)//2
            rows.append(dict(word="".join(map(str,w)),edges=E,lit=236+112*n))
            for old,N in seen.items():
                size=compare(M,N,p.net,True)["cells"]
                check(size==48*sum(a!=b for a,b in zip(w,old)),"Hamming distance")
                swaps+=1
            seen[w]=M
            if n<=1:
                # Include repeated and distinct marks for all small graphs.
                R=[g[0] for g in columns(lambda i,j:M[i][j],range(E))]
                for size in (4,6):
                    for a,b in pairs(R,2):
                        q=patches[size]
                        r=install(install(p,q,a),q,b)
                        geometry(r.net,size==6)
                        t=raw(r)
                        check(len(t)==12 and cleared(t,())==M[a][b],"bare replacement")
                        bare_tests+=1
            if n in (1,2,3) and not any(w[:-1]):
                for size,q in patches.items():
                    a,b=18,40+12*(n-1)
                    r=install(install(p,q,a),q,b)
                    geometry(r.net,size!=4)
                    t=raw(r)
                    check(len(t)==12 and cleared(t,())==M[a][b]==w[-1],"second opening")
                    bare_tests+=1
                    panels.append([n,w[-1],size,len(r.net),M[a][b]])
    w=tuple((i.bit_count()%2) for i in range(2026))
    r=reader(w)
    g=graph(len(w))
    check(r.bit(18,18)==1 and r.recover()==w and all(legal(g,r.paint(c)) for c in PROBES),"long chain")
    check(limits(0,1)==dict(adaptive=0,fixed=0),"empty")
    small=reader(())
    groups=columns(small.bit,range(36))
    triples=choose(small.bit,[s[0] for s in groups])
    return dict(previous=early,chains=rows,pair_tests=total+666,comparisons=swaps,
                bare_tests=bare_tests,two_patches=panels,
                long=dict(n=len(w),vertices=len(g),edges=len(r.masks)),
                core_classes=groups,working_triples=triples)


def verify_ui():
    html=(DIR.parent/"span.html").read_text("utf8")
    obj=json.loads(html.split('<script id="data" type="application/json">',1)[1].split("</script>",1)[0])
    check(obj==json.loads(json.dumps(ui_data())),"interactive input drift")


def ui_data():
    r=reader(())
    groups=columns(r.bit,range(36))
    reps=[s[0] for s in groups]
    kinds={r.row(h):i for i,h in enumerate(reps)}
    seq=[kinds[r.row(e)] for e in range(36)]
    for b in (0,1):
        r=reader((b,))
        seq.extend(kinds[r.row(e)[:36]] for e in range(36,48))
    return dict(matrix=[[r.bit(i,j) for j in reps] for i in reps],classes=seq,
                base=graph(0),block=base(2).net,reps=reps)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true",help="refresh local test data")
    args=p.parse_args()
    answer=lab()
    name=DIR/"span.json"
    if args.write:
        name.write_bytes((json.dumps(answer,ensure_ascii=False,indent=2)+"\n").encode())
    else:
        verify_ui()
    check(json.loads(name.read_bytes())==json.loads(json.dumps(answer)),"changed evidence")
    print("PASS",len(answer["chains"]),"chains,",answer["pair_tests"],"two-dot pairs,",
          answer["bare_tests"],"bare splices")
