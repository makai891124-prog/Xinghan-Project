"""Cross-check paths, paired moments, cube structure and the offline figure."""
from collections import Counter
from itertools import combinations,combinations_with_replacement,product
from math import comb
import argparse,ast,json,re

from check_residue import specimens,HERE
from check_moments import section,raw
from check_reach import make
from check_sector import bit
from foam import check
from flat import (try_path,rarest,first,small,prism,affine,pattern,cycles,demo)
from residue import system,strip,polynomial
from reach import physical
from sector import dot,sectors,score,choose


def js(t,s,d,pool):
    body=(HERE.parent/"flat.html").read_text("utf8")
    def get(name):
        return ast.literal_eval(re.search("const "+name+r"=(\[.*?\]);",body)[1])
    for a,g in ((t,"prism"),(s,"mask")):
        check(get(g)==[a.label[e]for e in range(len(a.label))],"figure masks")
    check(get("pool")==pool,"photo ids")
    check(get("rings")==[[v["toggle"],v["edges"]] for v in d["cycles"]],"cycles")
    check((d["origin"],d["basis"])==(67,[8,48,128]),"toggle convention")


def example(t):
    r=prism()
    rows=list(sectors(t))
    legacy=raw(section(r,r))
    pool=[x.projection for x in rows if x.accepts(())]
    hist=Counter()
    successful=set()
    for w in combinations(range(18),3):
        part=pattern(t,pool,w)
        parities={part[f"{i:03b}"]%2 for i in range(8)}
        b=bit(legacy,w+w)
        check(parities=={b} and score(rows,w+w)==b,"odd boxes")
        hist[",".join(map(str,sorted(part[f"{i:03b}"]for i in range(8))))]+=1
        if b:
            successful.add(w)
    for i in range(3):
        for w in combinations_with_replacement(range(18),i):
            check(not any(n%2 for n in pattern(t,pool,w).values()),"short read")
    def all_paths(ids,k,w):
        if not k:
            check(len(ids)==1 and tuple(sorted(w)) in successful,"descent")
            return 1
        n=0
        for e in range(18):
            for b in range(2):
                v=[x for x in ids if dot(t.label[e],x)==b]
                if 0<len(v) and 2*len(v)<=len(ids):
                    n+=all_paths(v,k-1,w+[e])
        check(n,"no smaller side")
        return n
    paths=all_paths(pool,3,[])
    check(len(successful)==124 and paths==2256,"example")
    return dict(paths=paths,triples=sum(hist.values()),bright=len(successful),
                hist=hist,colorings=len(legacy)),pool


def check_three(pool):
    code=Counter()
    for m in (0,1,2,3,8,13):
        w=tuple(i%2 for i in range(m))
        t=strip("D",w)
        rows=list(sectors(t))
        s=[x for x in rows if not x.genus]
        check(len(s)==8 and all(x.components==1 and not x.need for x in s),"single spheres")
        ids=[r.projection for r in s]
        graph=physical(m)
        data=cycles(t,graph,ids)
        if m==0:
            js(small(),t,data,pool)
            base=data
        tr=lambda e:e if e<36 else e+12*m
        check(data["cycles"]==[dict(edges=list(map(tr,v["edges"])),toggle=v["toggle"])
                                 for v in base["cycles"]],"shifted loops")
        cells=raw(make("D",w)) if m==0 else None
        for e,f in combinations_with_replacement(t.label,2):
            n=sum(v.accepts((e,f))for v in s)
            check(n%2==0,"cube")
            if cells is not None:
                check(bit(cells,(e,f))==0,"cellular cube")
                code[str(n)]+=1
        code["all_pairs"]+=comb(len(t.label)+1,2)
    return code


def cases():
    stats=Counter()
    misses=[]
    for name,a,b in specimens():
        t=system(a,b)
        rows=list(sectors(t))
        focus=first(t,rows)
        cut=rarest(t,rows)
        target=choose(t,rows=rows)
        if target["status"]!="one":
            check(focus["status"]!="one" and cut["status"]!="one","false positive")
            stats[target["status"]]+=1
            continue
        for code,record in (("focus",focus),("rarest",cut)):
            if record["status"]=="one":
                v=record["proposal"]
                check(polynomial(t,v["dots"])["origin"]==1,"wrong table")
                stats[code+"_success"]+=1
                stats[code+"_guaranteed"]+=int(v["guarantee"])
        if cut["status"]!="one":
            misses.append(dict(name=name,dots=target["dots"]))
        D=t.degree2//2
        active=[r for r in rows if not r.genus]
        if D>=2 and all(r.components==1 for r in active):
            ids=[r.projection for r in active]
            check(ids and (len(ids)<(1<<(D+1)) or not affine(ids)[0]),"large affine table")
            stats["single"]+=1
        for j in range(D%2,min(D,3)+1,2):
            for q in combinations(t.axes,j):
                z=try_path(t,rows,q)
                ids=z["ids"]
                if not ids:
                    continue
                k=z["k"]
                saw=False
                for probes in combinations_with_replacement(t.axes,k):
                    cnt=pattern(t,ids,probes)
                    values=[cnt["".join(x)]%2 for x in product("01",repeat=k)]
                    want=score(rows,q+probes+probes)
                    check(set(values)=={want},"same parity at every corner")
                    saw|=bool(want)
                    stats["corner_tables"]+=1
                if len(ids)==(2<<k):
                    check(saw!=affine(ids)[0],"equality classification")
                    stats["at_limit"]+=1
                    stats["at_limit_dark"]+=int(not saw)
                if len(ids)<(2<<k):
                    check(saw and z["status"]=="one","positive guarantee")
                    stats["inside_bound"]+=1
    return dict(stats=stats,misses=misses)


def audit():
    a,pool=example(small())
    return dict(example=a,cube=check_three(pool),sample=demo(),exploration=cases())


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    r=audit()
    file=HERE/"flat.json"
    if args.write:
        file.write_bytes((json.dumps(r,indent=2)+"\n").encode())
    check(json.loads(file.read_bytes())==r,"projection results changed")
    print("PASS",r["cube"],r["exploration"])
