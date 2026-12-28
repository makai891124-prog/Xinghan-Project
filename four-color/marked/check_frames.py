"""Geometric, polynomial and communication checks for frames.py. Local only."""
from __future__ import annotations
from collections import Counter
from itertools import product,combinations,combinations_with_replacement as pairs
import json
import ast,re,argparse
from random import Random

from echo import network
from frames import (MIRROR,QUARTER,ANCHORS,move,model,ROOTS,STRIPS,WITNESS,
                    dots,recover,fixed,fee,decode,adaptive)
from compass import renamed,alignments,links
from check_echo import normalize,assembly,geometry,raw,cleared
from foam import check,faces
from moments import orient
from span import DIR,legal


def inputs():
    def source(s):
        return (DIR.parent.parent/"Lean"/("FifteenFrame"+s+".lean")).read_text("utf8")
    def numbers(t):
        return ast.literal_eval(re.search(r"\[[\d,\s]+\]",t)[0])
    lean=source("Move")
    check(numbers(lean.split("def quarter ")[1])==list(QUARTER) and
          numbers(lean.split("def mirror ")[1])==list(MIRROR) and
          numbers(lean.split("def anchor ")[1])==list(ANCHORS),"Lean directions")
    t=source("Strip")
    def choices(sn):
        text=t.split("def "+sn+" ")[1].split("def ",1)[0]
        s=text.split("if c then ")[1].replace("true","1").replace("false","0")
        return [tuple(ast.literal_eval(a.strip())) for a in s.split("else")]
    check(choices("joints")==[ROOTS[3],ROOTS[2]] and choices("bars")==[STRIPS[3],STRIPS[2]],
          "Lean budget menu")
    h=network(1)
    f,=[g for g in alignments(h,h) if g.parity<0]
    check(tuple(f.edge[i] for i in range(36))==MIRROR and
          numbers(source("Reversal").split("def revSlot ")[1])==
          [f.edge[i]-36 for i in range(36,48)],"Lean opposite frame")


def core():
    g=network(0)
    maps=list(alignments(g,g))
    q=list(pairs(range(36),2))
    u=model(0,())
    pool=Counter(tuple(u.bit(s.edge[i],s.edge[j]) for i,j in q) for s in maps)
    charts=[model(f,()) for f in range(8)]
    check(len(maps)==16 and len(pool)==8 and all(pool[dots(v,q)]==2 for v in charts),"orbit")
    check(all(any(move(f)==tuple(s.edge[i] for i in range(36)) and
                  s.parity==(1 if f<4 else -1) for s in maps) for f in range(8)),"frames")
    loc=sorted(set(p for ring in faces(g) for p in pairs(sorted(ring),2)))
    joint=[p for p in q if all(r.bit(*p) for r in charts)]
    check(len(joint)==36 and set(loc).isdisjoint(joint),"common")
    check(not any(all(sorted([s.edge[i],s.edge[j]])==[i,j] for s in maps)
                  for i,j in joint),"equivariance")
    D=[(i,i) for i in range(36)]
    A=sorted(set(p for t in g for p in pairs(sorted(t),2)))
    sizes=[len({dots(z,menu) for z in charts}) for menu in (D,A,loc,q)]
    check(sizes==[2,2,8,8],"restricted readings")
    balanced={min(v,tuple(1-x for x in v)) for v in zip(*(dots(z,loc) for z in charts)) if sum(v)==4}
    check(len(balanced)==2,"cofacial halves")
    S=((0,1),(0,3),(2,19),(16,19))
    check(set(S)<=set(loc) and len({dots(z,S) for z in charts})==8,"four same-face queries")
    paths=[]
    for z in charts:
        p=[(0,1)]
        b=z.bit(*p[0])
        p.append((0,3) if b else (2,19))
        x=z.bit(*p[1])
        p.append((((2,18),(3,26)),((2,19),(2,18)))[b][x])
        check(set(p)<=set(loc),"same face")
        paths.append(dots(z,p))
    check(len(set(paths))==8,"adaptive same face")
    palettes={}
    keys=[]
    for z in charts:
        keys.append([palettes.setdefault(normalize(z.color(t)),len(palettes)) for t in (0,1)])
    check(len(palettes)==8 and Counter(v for t in keys for v in t)==Counter({k:2 for k in range(8)}),
          "shared coloring")
    return dict(automorphisms=len(maps),charts=sizes,balanced=len(balanced),matched=keys,
                common=joint,same_face_fixed=S,same_face_path=paths)


def changed_name(g,rng):
    n=len(g)
    edges=list(range(3*n//2))
    k=list(range(n))
    rng.shuffle(k)
    rng.shuffle(edges)
    return renamed(g,edges,k,[rng.randrange(3) for i in g],rng.randrange(2)),edges


def scenes():
    cases=points=rests=0
    rows=[]
    rng=Random(1122)
    for m in range(4):
        n=36+12*m
        g=network(m)
        charts={}
        q=list(pairs(range(n),2))
        for f,w in product(range(8),product((0,1),repeat=m)):
            p=assembly(w,move(f))
            geometry(p.net)
            check(Counter(map(orient,p.net))==Counter(map(orient,g)),"wrong incidence")
            t=raw(p)
            R=model(f,w)
            check(len(t)==12 and all(sum(chi)==2 for c,chi in t),"surface")
            check({normalize(c) for c,_ in t}=={normalize(R.color(k)) for k in (0,1)},"colors")
            check(all(legal(g,R.color(k)) for k in (0,1)),"at a vertex")
            if m<=2:
                for i,j in q:
                    check(cleared(t,(i,j))==R.bit(i,j),"wrong polynomial bit")
                    points+=1
            else:
                reps={}
                for e in range(n):
                    sig=tuple(c[e] for c,_ in t)
                    a=reps.setdefault(sig,e)
                    check(all(R.bit(e,j)==R.bit(a,j) for j in range(n)),"collapsed unequal rows")
                for i,j in pairs(reps.values(),2):
                    check(cleared(t,(i,j))==R.bit(i,j),"compressed polynomial")
                    rests+=1
            check(R.bit(*WITNESS)==1 and adaptive(m,R.bit)[0]==(f,w),"truthful reconstruction")
            charts[f,w]=R
            cases+=1
        common=[p for p in q if all(r.bit(*p) for r in charts.values())]
        loc=sorted({p for ring in faces(g) for p in pairs(sorted(ring),2)})
        check(len(common)==36+12*m and set(loc).isdisjoint(common),"shared marks")
        maps=list(alignments(g,g))
        if m==1:
            z,=[h.edge for h in maps if h.parity<0]
            for (f,w),R in charts.items():
                check(all(R.bit(z[i],z[j])==charts[f^4,(1-w[0],)].bit(i,j) for i,j in q),"mirror")
        local=len({dots(r,loc) for r in charts.values()})
        check(local==4+4*2**m and len({dots(r,q) for r in charts.values()})==8*2**m,
              "which table")
        invariant=sum(all(sorted((s.edge[i],s.edge[j]))==[i,j] for s in maps) for i,j in common)
        check(invariant==(0 if m<2 else len(common)),"invariance")
        # The interface receives only the disguised geometry, the allowed
        # question function and the task. Preserve the ambiguity when m<2.
        for R in charts.values():
            h,t=changed_name(g,rng)
            inv={e:i for i,e in enumerate(t)}
            def oracle(a,b):
                return R.bit(inv[a],inv[b])
            mark,l=recover(h,lambda *_:1/0,goal="mark")
            check(not l and oracle(*mark)==1,"witness without oracle")
            for flex in (True,False):
                fun,path=recover(h,oracle,flex=flex)
                check(all(fun(t[i],t[j])==R.bit(i,j) for i,j in q),"relative chart")
                col,_=recover(h,oracle,"color",flex=flex)
                check(normalize([col[v] for v in t]) in {normalize(R.color(k)) for k in (0,1)},
                      "compatible after relabelling")
        rows.append(dict(m=m,web_automorphisms=len(maps),common=len(common),invariant=invariant,
                         same_face=local,full=len(charts)))
    return dict(webs=rows,states=cases,polynomials=points,by_type=rests)


def campaign():
    rng=Random(119)
    trials=0
    record=[]
    for m in range(1,5):
        cases=list(product(range(8),product((0,1),repeat=m)))
        for e in range(4):
            qs=fixed(m,e)
            packs=[]
            for f,w in cases:
                z=model(f,w)
                rawbits=dots(z,qs)
                val=sum(x<<i for i,x in enumerate(rawbits))
                packs.append(val)
                if e==0 or (e==1 and m<=3) or (e==2 and m==1):
                    settings=(q for d in range(e+1) for q in combinations(range(len(qs)),d))
                else:
                    settings=[(),rng.sample(range(len(qs)),e)]
                for loc in settings:
                    v=list(rawbits)
                    for i in loc:v[i]^=1
                    check(decode(m,e,v)==(f,w),"bad fixed decoding")
                    trials+=1
            low=min((x^y).bit_count() for x,y in combinations(packs,2))
            check(low==2*e+1,"wrong minimum distance")
            record.append([m,e,len(qs),low])
    stress=[]
    for m in (7,23,64,257):
        g=network(m)
        check(links(g)[2].count(((4,5),(4,7),(5,7)))==1,"landmark")
        for f in range(8):
            w=tuple(rng.randrange(2) for _ in range(m))
            z=model(f,w)
            check(adaptive(m,z.bit)[0]==(f,w),"adaptive long")
            for e in (0,1,2,5):
                qs=fixed(m,e)
                v=list(dots(z,qs))
                for i in rng.sample(range(len(qs)),e):v[i]^=1
                check(decode(m,e,v)==(f,w),"fixed long")
                trials+=1
        stress.append([m,m+3,fee(m,0),fee(m,1),fee(m,2),fee(m,5)])
    return dict(trials=trials,distances=record,stress=stress)


def ui_data():
    spectra=core()
    frame=[]
    for f in range(8):
        R=model(f,())
        frame.append("".join(str(R.bit(i,j)) for i,j in pairs(range(36),2)))
    paint={}
    for f,keys in enumerate(spectra["matched"]):
        for v,t in enumerate(keys):
            paint[t]="".join(str(j+1) for j in normalize(model(f,()).color(v)))
    return dict(charts=frame,paint=spectra["matched"],colors=[paint[k] for k in range(8)],
                probes=[list(q) for q in fixed(6,0)],anchors=list(ANCHORS),
                geometry=[list(t) for t in network(0)],faces=[list(t) for t in faces(network(0))])


def lab():
    inputs()
    return dict(bare=core(),raw=scenes(),fixed=campaign())


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true",help="refresh evidence")
    args=p.parse_args()
    r=lab()
    name=DIR/"frames.json"
    if args.write:
        name.write_bytes((json.dumps(r,indent=2)+"\n").encode())
    else:
        html=(DIR.parent/"frames.html").read_text("utf8")
        data=html.split('<script id="data" type="application/json">',1)[1].split("</script>",1)[0]
        check(json.loads(data)==ui_data(),"web data")
    check(json.loads(name.read_bytes())==json.loads(json.dumps(r)),"evidence changed")
    print("PASS",r["raw"]["states"],"states,",r["raw"]["polynomials"],"direct cells,",
          r["raw"]["by_type"],"type representatives,",r["fixed"]["trials"],"fixed trials")
