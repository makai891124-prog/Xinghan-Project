"""Offline geometry-only holdout. Lock the inputs and code before both rules."""
from __future__ import annotations
from pathlib import Path
from collections import Counter
import hashlib,argparse,json

from spheres import dual,belts,flipped,relabel
from policy import trainset,evaluations
from challenge import key
from guard import choices,pairing,forecast,bridges
from foam import check,faces,truncated,DODECA,TETRA,THETA
from moments import movie
from residue import system
from sector import sectors
from flat import first,rarest

HERE=Path(__file__).resolve().parent
BASE=HERE/"checks"
SOURCES=("spheres.py","foam.py","policy.py","challenge.py","guard.py","moments.py","graft.py",
         "flat.py","residue.py","sector.py","cut_study.py")
LIMIT=12


def sha(b):
    return hashlib.sha256(b).hexdigest()


def prior():
    blocked={key(g) for _,g in (*trainset(),*evaluations())}
    for filename in ("challenge-plan","guard-plan"):
        blocked.update(r["key"] for r in json.loads((BASE/(filename+".json")).read_bytes())["items"])
    blocked.update(key(g)for g in (THETA,TETRA,DODECA))
    blocked.add(key(tuple(map(tuple,json.loads((BASE/"panel30.json").read_bytes())["net"]))))
    blocked.update(key(dual(belts(n,k))) for n in range(4,10)for k in range(1,6))
    return blocked


def inputs():
    blocked=prior()
    for floor in (3,4,5):
        used=0
        for j in range(320):
            n=5+j%3
            k=3 if floor==5 else 2+(j//3)%2
            r=13+j%37
            seed=871700+1000*floor+j
            g=dual(flipped(belts(n,k),r,seed,floor))
            h=key(g)
            if h in blocked:
                continue
            blocked.add(h)
            v=70514+100*floor+used
            reverse=bool(used%2)
            y=relabel(g,v,reverse)
            check(key(y)==h,"frame changed graph")
            meta=dict(floor=floor,sample=used,n=n,k=k,flips=r,seed=seed,
                      frame=v,mirror=reverse,key=h,vertices=len(g),shortest=min(map(len,faces(y))))
            yield meta,y
            used+=1
            if used==32:
                break
        check(used==32,"not enough distinct inputs")


def lock():
    return dict(limit=LIMIT,files={n:sha((HERE/n).read_bytes()) for n in SOURCES},
                items=[m for m,_ in inputs()])


def half(g):
    history=[]
    while g:
        info=pairing(g)
        for m,k in choices(g):
            if forecast(m,info):
                continue
            try:
                if bridges(k):
                    continue
            except ValueError:
                continue
            history.append(m)
            g=k
            break
        else:
            return None
    return history


def judge(u,answer):
    if answer["status"]!="one":
        return dict(status=answer["status"])
    v=answer["proposal"]
    q=v["dots"]
    a=list(u.factors[u.seeds:])+[u.labels[i] for i in q]
    highest=sum(2<<(2*i) for i in range(u.seeds))
    check(len(a)==2*u.seeds and truncated(a)=={highest},"independent coefficient failed")
    return dict(status="one",dots=q,start=v["count"],k=v["k"],guarantee=v["guarantee"])


def trial(g):
    steps=half(g)
    if steps is None:
        return dict(status="blocked")
    u=movie(g,steps)
    d=system(u,u)
    item=dict(steps=steps,free=u.seeds,D=d.degree2//2)
    if u.seeds>LIMIT:
        return dict(item,status="cap")
    rows=list(sectors(d))
    a=first(d,rows)
    b=rarest(d,rows)
    # Only now read the independent degree-bounded coefficient test.
    feasible=bool(truncated(list(u.factors[u.seeds:])))
    check(feasible or a["status"]!="one" and b["status"]!="one","impossible success")
    return dict(item,status="scored",sectors=len(rows),spheres=sum(not r.genus for r in rows),
                focus=judge(u,a),rarest=judge(u,b),feasible=feasible)


def counts(items):
    r=Counter()
    for i in items:
        r["total"]+=1
        r[i["status"]]+=1
        if i["status"]=="scored":
            r["possible"]+=int(i["feasible"])
            flags=[int(i[u]["status"]=="one") for u in ("focus","rarest")]
            r["both" if sum(flags)==2 else "focus_only" if flags[0] else "rarest_only" if flags[1]
              else "neither"]+=1
            for u,b in zip(("focus","rarest"),flags):
                r[u]+=b
                r[u+"_small"]+=int(i[u].get("guarantee",False))
    return dict(r)


def compare(plan):
    check(lock()==plan,"input or source mismatch")
    z=[]
    for meta,g in inputs():
        z.append(dict(trial(g),floor=meta["floor"],sample=meta["sample"]))
    return dict(all=counts(z),groups={str(f):counts([x for x in z if x["floor"]==f])for f in (3,4,5)},
                trials=z)


def main():
    p=argparse.ArgumentParser()
    p.add_argument("stage",choices=("lock","test","replay"))
    stage=p.parse_args().stage
    plan=BASE/"cuts-plan.json"
    data=BASE/"cuts.json"
    if stage=="lock":
        t=lock()
        with plan.open("xb") as f:
            f.write((json.dumps(t,indent=2)+"\n").encode())
        print("LOCK",len(t["items"]),sha(plan.read_bytes()))
        return
    obj=compare(json.loads(plan.read_bytes()))
    raw=(json.dumps(obj,separators=(",",":"))+"\n").encode()
    if stage=="test":
        with data.open("xb") as f:
            f.write(raw)
    check(data.read_bytes()==raw,"results changed")
    print("PASS",obj["all"],obj["groups"])


if __name__=="__main__":
    main()
