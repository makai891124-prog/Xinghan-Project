"""Compare the all-n proof with physical pictures, even for the dark tables."""
import argparse,json
from collections import Counter
from itertools import combinations_with_replacement
from random import Random
from check_moments import raw,section,cleared
from check_residue import HERE
from residue import system,rebase
from sector import sectors,score
from wheel import check,columns,film,plan,parts,routes,read,twice,totals,paired,cubes


def exact(n,uncached):
    a=film(n)
    terms=raw(section(a,a))
    check(len(terms)==2**n+2*(-1)**n,"independent records")
    alias={}
    for x,y,r in columns(n):
        check(all(c[x]==c[y]for c,w in terms),"two physical rails")
        alias[x]=alias[y]=x
        alias[r]=r
    cache={}
    observed=Counter()
    just_rails=set()
    plans=0
    for dots in combinations_with_replacement(range(3*n),n):
        key=tuple(sorted(alias[e]for e in dots))
        if uncached or key not in cache:
            cache[key]=cleared(terms,dots)
        paths=routes(n,dots)
        u=len(paths)
        check(cache[key]==u%2,"clearing denominators disagrees")
        check(twice(n,dots)==(u==2),"two routes")
        observed[u]+=1
        panels=parts(n,dots)
        if all(q==1 for d,q in panels):
            vec=tuple(d for d,q in panels)
            w=[d for d in vec if d!=1]
            alt=bool(w) and all(x in (0,2) and w[i-1]!=x for i,x in enumerate(w))
            check(alt==(u==1),"rail criterion")
            if u==1:
                just_rails.add(vec)
        if dots==tuple(sorted(plan(n))):
            check(u==1,"construction failed")
            plans+=1
    target=totals(n)
    check(plans==1 and len(just_rails)==target["rail_vectors"],"rails")
    check(sum(observed.values())==target["total"] and
          [observed[k]for k in range(3)]==[target[s]for s in ("zero","one","two")],"trace formula")
    return dict(size=n,physical=sum(observed.values()),aliases=len(cache),
                records=len(terms),zero=observed[0],one=observed[1],two=observed[2],
                plan=list(plan(n)),rails=len(just_rails))


def projections(n):
    a=film(n)
    t=rebase(system(a,a),tuple(x for x,y,r in columns(n)))
    check(t.degree2==2*n,"geometric degree")
    rows=list(sectors(t))
    base=(columns(n)[0][0],) if n%2 else ()
    pool=[x.projection for x in rows if x.accepts(base)]
    check(len(set(pool))==len(pool) and set(pool)==cubes(n),"two crossing cubes")
    check(len(pool)==2*((1<<(n//2))-1),"shared corner")
    check(score(rows,plan(n))==1,"plan")
    hist=Counter()
    if n<=9:
        for q in combinations_with_replacement(range(3*n),n//2):
            b=paired(n,q)
            check(read(n,base+q+q)==b,"basis test")
            if n<=6:
                check(score(rows,base+q+q)==b,"paired projection")
            if b:
                check(len(set(q))==len(q),"repeated probe")
            hist[b]+=1
        check(hist[1]==totals(n)["paired"],"count of paired readings")
    rng=Random(n)
    tests=0
    for i in range(128):
        if i%2:
            w=list(range(n))
            for j in range(n):
                w[j]=rng.choice(columns(n)[j])
            w=tuple(w)
        else:
            w=tuple(rng.randrange(3*n)for _ in range(n))
        u=len(routes(n,w))
        check(score(rows,w)==(u%2) and twice(n,w)==(u==2),"sector reading")
        tests+=1
    return dict(size=n,rows=len(pool),tested=sum(hist.values()),paired=hist[1]if hist else None,
                samples=tests)


def large():
    for n in (11,12,17,32,63,64,129,256,999,1000,10001):
        p=plan(n)
        check(read(n,p)==1,"long plan")
        check(len(routes(n,[r for x,y,r in columns(n)]))==2,"long double")
        check(len(routes(n,[x for x,y,r in columns(n)]))==2,"long rail")
    return [11,12,17,32,63,64,129,256,999,1000,10001]


def audit(uncached=False):
    all_cases=[exact(n,uncached)for n in range(3,7)]
    probes=[projections(n)for n in range(3,13)]
    return dict(totals=[dict(n=n,**totals(n))for n in range(3,16)],all_cases=all_cases,
                paired=probes,long=large())


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--uncached",action="store_true",help="clear denominators again for equal rail tags")
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    w=audit(args.uncached)
    dest=HERE/"wheel.json"
    if args.write:
        dest.write_bytes((json.dumps(w,indent=2)+"\n").encode())
    check(json.loads(dest.read_bytes())==w,"wheel references")
    print("PASS",sum(v["physical"]for v in w["all_cases"]),
          "markings,",sum(v["tested"]for v in w["paired"]),"paired, uncached",args.uncached)
