"""One-pass comparison. Freeze inputs and code before revealing either arm.

Compare the existing geometry order with exactly the same order plus one
pre-move condition on the old faces. No training, retries or tuning here.
"""
from __future__ import annotations
from collections import Counter, defaultdict
from pathlib import Path
import argparse
import hashlib
import json

from challenge import key, verify
from directions import search
from foam import check, faces, forms, reductions
from policy import describe, evaluations, trainset
from spheres import belts, dual, flipped, oriented, relabel

BASE = Path(__file__).resolve().parent
DIR = BASE/"checks"
FILES = ("foam.py","sparse.py","spheres.py","policy.py","directions.py","challenge.py",
         "sweep.py","certificates.py","guard.py")


def chamber(i):
    """Fill the four faces of a tetrahedron with disks cut from four spheres."""
    ts = []
    fresh = 4
    for j,hole in enumerate(((0,1,2),(0,3,1),(1,3,2),(2,3,0))):
        h = belts(5+(i+j)%2,2+((i+2*j)//4)%2)
        u = flipped(h,5+j+2*i,105220+4*i+j,4+(j%2))
        a,b,c = hole
        mapping = dict(zip(u[0],(a,c,b)))
        for x in sorted({r for t in u for r in t}):
            if x not in mapping:
                mapping[x] = fresh
                fresh += 1
        ts.extend(tuple(mapping[r] for r in tri) for tri in u[1:])
    oriented(ts)
    return tuple(ts)


def cases():
    for floor in (4,5):
        for i in range(16):
            t = belts(6+i%4,8+i//4)
            s = flipped(t,70+9*i,515021+floor*80+i,floor)
            yield f"flip{floor}-{i:02}", dual(s)
    for i in range(16):
        yield f"four-disks-{i:02}",dual(chamber(i))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pack(obj):
    return (json.dumps(obj,separators=(",",":"))+"\n").encode()


def lock():
    prior = {key(g) for _,g in (*trainset(),*evaluations())}
    prior.update(r["key"] for r in json.loads((DIR/"challenge-plan.json").read_bytes())["items"])
    items = []
    for i,(tag,g) in enumerate(cases()):
        certified = key(g)
        check(certified not in prior, "input overlap "+tag)
        prior.add(certified)
        sizes = list(map(len,faces(g)))
        items.append(dict(tag=tag,key=certified,vertices=len(g),minimum=min(sizes),
                          seed=650911+i,mirror=bool(i%2)))
    check(len(items)==48,"wrong test size")
    return dict(files={p:sha((BASE/p).read_bytes()) for p in FILES},
                directions=1,limit=128,paths=1,items=items)


def pairing(g):
    """For each ordered wedge give its incident face. Record each shared edge."""
    rings = faces(g)
    corner,edges = {},defaultdict(list)
    for i,f in enumerate(rings):
        for j,e in enumerate(f):
            check((f[j-1],e) not in corner, "repeated corner")
            corner[f[j-1],e] = i
            edges[e].append(i)
    pairs = defaultdict(list)
    for e,(i,j) in edges.items():
        pairs[tuple(sorted((i,j)))].append(e)
    return corner,pairs


def forecast(m, info):
    """A single contraction identifies the two faces opposite the old rung."""
    if m[0] != "zip":
        return []
    _,e,a,d,b,c = m
    corner,pairs = info
    i,j = corner[a,b],corner[c,d]
    return sorted(pairs.get(tuple(sorted((i,j))),())) if i != j else []


def bridges(g):
    return sorted(e for f in faces(g) for e,n in Counter(f).items() if n>1)


def choices(g):
    # Same preference and stable order as policy.trail(...,"geometry",0).
    candidates = list(reductions(g))
    forced = [p for p in candidates if p[0][0]=="tri"]
    if not forced:
        forced = [p for p in candidates if p[0][2]==p[0][3] or p[0][4]==p[0][5]]
    if forced:
        return forced
    feature = describe(g)
    return sorted(candidates,key=lambda p:(feature(p[0])[:2],-sum(feature(p[0])[2:])))


def study(net, guard):
    g = net
    path,alerts = [],[]
    first = None
    counts = Counter()
    while g:
        pairs = choices(g)
        info = pairing(g)
        counts["generated"] += len(pairs)
        for m,h in pairs:
            counts["tested"] += 1
            claimed = forecast(m,info)
            try:
                actual = bridges(h)
            except ValueError:
                counts["invalid"] += 1
                continue
            if first is None:
                counts["predictions"] += 1
                check(claimed==actual, "bridge forecast disagrees with independent faces")
                if claimed:
                    alerts.append([len(path)+1,m[1],claimed])
                    if guard:
                        continue
                    first = len(path)+1
            g = h
            path.append(m)
            break
        else:
            return dict(status="blocked",steps=path,alerts=alerts,first=first,counts=dict(counts))
    seeds,fs,_ = forms(path)
    sol,states,cap = search(len(seeds),fs,width=1,limit=128)
    status = "hit" if sol else ("budget" if cap else "zero-factor" if 0 in fs
                              else "degree" if len(fs)>2*len(seeds) else "unresolved")
    if sol:
        verify(net,path,sol)
    return dict(status=status,steps=path,alerts=alerts,first=first,counts=dict(counts),
                cups=len(seeds),zips=len(fs),states=states,solution=sol)


def compare(plan):
    out = []
    for (tag,g),row in zip(cases(),plan["items"],strict=True):
        check(tag==row["tag"],"wrong test order")
        v = relabel(g,row["seed"],row["mirror"])
        check(not bridges(v) and key(v)==row["key"], "input changed")
        a = study(v,False)
        b = study(v,True)
        if not a["alerts"]:
            check(a==b, "action changed despite no trigger")
        out.append(dict(tag=tag,old=a,new=b))
        print(tag,a["status"],b["status"],len(b["alerts"]),flush=True)
    print(Counter((p["old"]["status"],p["new"]["status"]) for p in out))
    return out


def main():
    p = argparse.ArgumentParser()
    p.add_argument("mode",choices=["lock","test","replay"])
    args = p.parse_args()
    plan = lock()
    frozen,result = DIR/"guard-plan.json",DIR/"guard.json"
    print("plan",sha(pack(plan)),len(plan["items"]),"graphs",flush=True)
    if args.mode == "lock":
        with frozen.open("xb") as f:
            f.write(pack(plan))
        return
    check(frozen.read_bytes()==pack(plan),"changed plan")
    rows = compare(plan)
    if args.mode == "test":
        with result.open("xb") as f:
            f.write(pack(rows))
    else:
        check(result.read_bytes()==pack(rows),"replay failed")
        print("PASS guard replay")


if __name__ == "__main__":
    main()
