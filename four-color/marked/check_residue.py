"""Compare the unpinned top coefficient with independent cellular numerators."""
from collections import Counter
from itertools import combinations_with_replacement,product
from random import Random
from functools import lru_cache
import argparse,json
from check_moments import (section,raw,batch,THETA,TETRA,DODECA,dual,belts,HERE)
from check_reach import evaluate,polynomial as mono,make
from check_tangent import times,S,D,P,ONE
from reach import parts
from tangent import lab
from residue import (movie,system,rebase,strip,polynomial,origin,sample,Frontier)
from moments import certificate
from foam import check


def specimens():
    nets=[THETA,TETRA,DODECA]+[dual(belts(*v)) for v in
        ((4,1),(5,1),(6,1),(4,2),(5,2),(5,3),(6,3))]
    for i,g in enumerate(nets):
        pool=batch(g,6)
        for j,(a,b) in enumerate(combinations_with_replacement(pool,2)):
            yield "batch-%d-%d"%(i,j),a,b
    z=batch(dual(belts(5,3)),9)[7]
    yield "hidden-zero",z,z
    x=json.loads((HERE/"panel30.json").read_bytes())
    a,b=(movie(x["net"],x["film"],u) for u in (None,x["rotation"]))
    yield "same",a,a
    yield "turn",a,b
    for k,a in parts().items():
        yield k,a,a


@lru_cache(None)
def expand(i,j,k):
    out=ONE
    for f,n in zip((S,D,P),(i,j,k)):
        for _ in range(n):
            out=times(out,f)
    return out


def verify(t,dots,z):
    den,num=evaluate(t,dots)
    q=set()
    for v in z["sdp"]:
        q^=expand(*v)
    check(num==times(q,mono((0,0,0),den)),"cellular mismatch")


def one_side(a,b,rng,stats):
    data=system(a,b)
    e=list(sorted(data.label))
    rng.shuffle(e)
    other=rebase(data,e)
    h=len(data.axes)
    r=origin(data)
    rr=origin(other)
    key=("minimum","defect","status","degree")
    check(all(r.get(k)==rr.get(k) for k in key),"basis changed threshold")
    stats["changed_axes"]+=int(data.axes!=other.axes)
    stats["mixed_axes"]+=int(any(other.label[i].bit_count()>1 for i in data.axes))
    pin=certificate(a,b)
    check(pin["status"]==r["status"],"wrong status")
    if "dots" in r:
        u=pin["threshold"]
        check(r["minimum"]==u+(data.degree2//2-u)%3,"rounding")
        stats["rounded_up_"+str(r["minimum"]-u)]+=1
    terms=raw(section(a,b))
    stats["cell_terms"]+=len(terms)
    check(bool(terms)==("dots" in r),"support")
    samples={tuple(rng.choice(e)for _ in range(i))for i in range(11)}
    samples.add(tuple([e[0]]*6))
    for record in (r,rr,pin):
        if "dots" in record:
            samples.add(tuple(record["dots"]))
    for q in sorted(samples):
        out=polynomial(data,q)
        verify(terms,q,out)
        check(polynomial(data,q,list(reversed(range(h))))["coefficient"]==out["coefficient"],
              "elimination order")
        check(polynomial(other,q)["coefficient"]==out["coefficient"],"transport")
        stats["tests"]+=1
        stats["nonzero"]+=int(bool(out["sdp"]))
        stats["max_terms"]=max(stats["max_terms"],len(out["sdp"]))
    if "dots" in r:
        for record in (r,rr):
            v=polynomial(data,record["dots"])
            check((0,0,r["defect"]) in v["sdp"] and
                  v["origin"]==int(r["status"]=="one"),"missing degree witness")
    return r["status"]


def connectors(k,w,rng,stats):
    m=len(w)
    t=strip(k,w)
    check((len(t.axes),t.degree2,t.rank)==(8,4,10),"compressed")
    r=origin(t)
    check(r["minimum"]==(5 if k=="D" else 2),"long threshold")
    v=strip(k,w,False)
    check((len(v.axes),v.degree2,v.rank)==(8,4,10+4*m),"raw")
    check(origin(v)["dots"]==r["dots"],"axis marks")
    samples=[(18,55+12*m,40,0,0)if m else (18,55,0,0,21),
            tuple(r["dots"]),(18,55+12*m,0,0),(18,55+12*m)]
    if m<3:
        samples.append(samples[0]+tuple(rng.randrange(len(t.label))for _ in range(3)))
    direct=raw(make(k,w)) if m<2 else None
    oracle=lab(k,w)
    for q in samples:
        z=polynomial(t,q)
        stats["compressed_cells"]+=1
        if len(q)<=5:
            monomials={2:((0,0,0),),4:((2,0,0),(0,1,0)),5:((3,0,0),(1,1,0),(0,0,1))}
            want=sorted(a for i,a in enumerate(monomials[len(q)])if oracle(q)>>i&1)
            check(z["sdp"]==want,"jet mismatch")
            stats["jet"]+=1
        if m<3 or q==samples[0]:
            b=polynomial(v,q)
            check(b["coefficient"]==[(i,j,l+4*m) for i,j,l in z["coefficient"]],"rank power")
            stats["uncompressed_cells"]+=1
        if direct is not None:
            verify(direct,q,z)
            stats["joined_direct"]+=1
    return dict(blocks=m,kind=k,free=len(t.axes),before=v.rank,after=t.rank,
                minimum=r["minimum"],markers=r["dots"])


def control():
    panel={}
    for k in ("same","turn"):
        t=sample(k)
        v=origin(t)
        panel[k]=dict(certificate=v,witness=polynomial(t,v["dots"]),fixed=polynomial(t,[39]),
                      mixed=polynomial(t,[39,0,0,1]))
    check(panel["same"]["witness"]["sdp"]==[(0,0,1)] and
          panel["turn"]["witness"]["sdp"]==[(0,0,0)] and
          panel["turn"]["mixed"]["sdp"]==[(0,0,1),(3,0,0)],"control")
    for f in (origin,polynomial):
        try:
            f(t,limit=0)
        except Frontier:
            continue
        raise ValueError("frontier became zero")
    return json.loads(json.dumps(panel))


def audit():
    rng=Random(41726)
    stats=Counter()
    cases=Counter(one_side(a,b,rng,stats) for _,a,b in specimens())
    long=[]
    for k in "DCS":
        for m in range(3):
            for w in product(range(2),repeat=m):
                connectors(k,w,rng,stats)
        for m in (11,300):
            w=tuple(rng.randrange(2) for _ in range(m))
            long.append(connectors(k,w,rng,stats))
    return dict(cases=cases,counts=stats,panel=control(),long=long)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    a=p.parse_args()
    r=audit()
    file=HERE/"residue.json"
    if a.write:
        file.write_bytes((json.dumps(r,indent=2)+"\n").encode())
    check(json.loads(file.read_bytes())==r,"residue results changed")
    print("PASS",r["cases"],r["counts"])
