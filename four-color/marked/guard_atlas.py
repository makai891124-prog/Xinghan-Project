"""Root a dual tree, complete the remaining edges, export pre-move proofs.

No color, no residual graph, no heuristic evaluation in the forest algorithm.
The compared candidates and their expected edge names come from guard.json.
"""
from __future__ import annotations
from collections import defaultdict, deque
from pathlib import Path
import argparse
import json
from certificates import nat, run, vector
from guard import DIR, cases, check, faces, key, pack, pairing, reductions, relabel, sha


def atlas(g):
    """Return incident regions, oriented spanning tree and order of propagation."""
    side = defaultdict(list)
    for r, f in enumerate(faces(g)):
        for e in f:
            side[e].append(r)
    dual = defaultdict(list)
    for e,(u,v) in side.items():
        check(u != v, "old bridge")
        dual[u].append((e,v))
        dual[v].append((e,u))
    # Orient a dual spanning tree outward from region 0.
    root = deque([0])
    seen = {0}
    forest = []
    while root:
        u = root.popleft()
        for e,v in dual[u]:
            if v not in seen:
                seen.add(v)
                side[e] = [u,v]
                forest.append(e)
                root.append(v)
    check(len(seen)==len(dual), "disconnected dual")
    # Two supported sides of a triangle determine the third.
    steps, reached = [], set(forest)
    while len(reached)<len(side):
        before = len(reached)
        for t in g:
            if len(reached.intersection(t))==2:
                steps.append(t)
                reached.update(t)
        check(len(reached)>before, "cannot propagate")
    return dict(side), forest[::-1], steps


def alerts():
    plan = json.loads((DIR/"guard-plan.json").read_bytes())["items"]
    table = json.loads((DIR/"guard.json").read_bytes())
    for (tag,g),p,row in zip(cases(),plan,table,strict=True):
        q = row["new"]
        if not q["alerts"]:
            continue
        net = relabel(g,p["seed"],p["mirror"])
        check(tag == p["tag"] == row["tag"] and key(net)==p["key"],"case changed")
        timeline = defaultdict(dict)
        for step,rung,bad in q["alerts"]:
            timeline[step][rung] = bad
        for step,m in enumerate(q["steps"],1):
            moves = dict(reductions(net))
            if step in timeline:
                want = timeline[step]
                check(m[0]=="zip" and m[1] not in want, "unexpected replacement")
                for e,expected in [*want.items(),(m[1],[])]:
                    cut, = [r for r in moves if r[:2]==("zip",e)]
                    yield tag,step,net,cut,expected
                if step == max(timeline):
                    break
            net = moves[tuple(m)]


def triples(xs):
    return "[\n  "+",\n  ".join("("+",".join(map(nat,t))+")" for t in xs)+"]"


def proof(g,m,bad):
    _,e,a,d,b,c = m
    rest = [t for t in g if e not in t]
    check(len(g)==len(rest)+2,"not two ends")
    for i,j in ((a,b),(c,d)):
        check(any(t in g for t in ((e,i,j),(i,j,e),(j,e,i))), "port order")
    side, tree, seq = atlas(g)
    # The two nominated stars are listed in e-first order in the Lean header.
    seq = [t[t.index(e):]+t[:t.index(e)] if e in t else t for t in seq]
    corner,_ = pairing(g)
    x,u,v = corner[e,a],corner[a,b],corner[c,d]
    check(x==corner[d,e],"common side")
    plane = [side.get(i,(0,0)) for i in range(max(side)+1)]
    for i in (e,a,b,c,d,x,u,v):
        nat(i)
    src = f"""import FifteenPreflight

set_option maxHeartbeats 64000000
set_option maxRecDepth 20000

namespace Witness
open Xinghan.Marked Xinghan.Marked.Forecast
def t : List (Star Nat) := {triples(rest)}
def env : List (Nat × Nat) := {triples(plane)}
def side (i : Nat) := env[i]?.getD (0,0)
def tree : List Nat := {vector(tree)}
def spreadOrder : List (Star Nat) := {triples(seq)}
def graph := rung {e} {a} {b} {c} {d} t

theorem certificate : NoBridge graph ∧ Shows t {a} {b} {c} {d} {vector(bad)} := by
  have p : Ports {e} {a} {b} {c} {d} t := by constructor <;> decide
  have verified : tested graph side tree spreadOrder = true := by decide
  exact certify (x:={x}) (u:={u}) (v:={v}) p verified
    (by decide) (by decide) (by decide) (by decide)
#print axioms certificate
end Witness
"""
    return src, dict(faces=len(tree)+1,propagated=len(seq),common=x,opposite=[u,v])


def export(lean=False, out=None):
    records = []
    for tag,step,g,m,bad in alerts():
        e = m[1]
        src, spec = proof(g,m,bad)
        fingerprint = sha(src.encode())
        rec = dict(tag=tag,vertices=len(g),step=step,rung=e,bad=bad,**spec,sha256=fingerprint)
        print(tag, step, e, spec["opposite"], bad, flush=True)
        if out:
            out.mkdir(exist_ok=True,parents=True)
            (out/f"{tag}-{e}.lean").write_bytes(src.encode())
        if lean:
            print(run(src), flush=True)
        records.append(rec)
    check(len(records)==10, "changed comparison")
    return records


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", action="store_true")
    p.add_argument("--out", type=Path)
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    data = pack(export(args.lean,args.out))
    script = DIR/"guard-atlas.json"
    if args.write:
        with script.open("xb") as f:
            f.write(data)
    else:
        check(data==script.read_bytes(), "different pre-move witnesses")
    print("PASS all ten forecasts", "and kernel checks" if args.lean else "(text only)")
