"""Second check of the locked trial. Only the two capped cases are rerun
with a larger allowance. Verify the actual edge marks by small elimination
certificates in Lean, one generated theorem per distinct marked input.
"""
from __future__ import annotations
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from itertools import combinations
import argparse,json
from cut_study import BASE,sha,inputs,check,judge,movie,system,sectors,first,rarest
from certificates import vector,nat,array,run
from directions import project
from foam import indices

def isolate(u,dots,k=1,cap=2000):
    n=u.seeds
    v=tuple(sorted(u.factors+tuple(u.labels[e]for e in dots)))
    calls=0
    @lru_cache(None)
    def go(active,rows):
        nonlocal calls
        calls+=1
        if calls>cap:return
        if not rows:return ()
        candidates=[]
        for t in range(1,min(k,active.bit_count())+1):
            for S in combinations(indices(active),t):
                x=sum(1<<j for j in S)
                z=project(rows,x)
                if z is not None:candidates.append((t,len(set(z)),x,z))
            if candidates:break
        for _,_,x,r in sorted(candidates):
            t=go(active^(x&-x),r)
            if t is not None:return (x,)+t
    return go((1<<n)-1,v),calls


def proof(g,u,dots,route):
    tags=array(indices(u.labels[i]) for i in range(len(u.labels)))
    header="[\n  "+",\n  ".join("("+",".join(map(nat,t))+")"for t in g)+"]"
    spec=[list(indices(x)) for x in route]
    return f"""import FifteenAtEdge

set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

namespace Witness
open Xinghan.Marked Xinghan.Marked.AtEdge

def net : List (Star Nat) := {header}
def tags : List (List Nat) := {tags}
def label (e : Nat) := tags[e]?.getD []
def zips : List (List Nat) := {array(indices(x)for x in u.factors[u.seeds:])}
def dots : List Nat := {vector(dots)}
def s : List Nat := {vector(t[0]for t in spec)}
def vs : List (List Nat) := {array(t[1:]for t in spec)}
def ls := marked label dots zips
theorem present : live net dots := by
  have h : dots.all (fun e => net.any fun v => decide (e=v.1 ∨ e=v.2.1 ∨ e=v.2.2))=true := by decide
  simpa only [List.all_eq_true,List.any_eq_true,decide_eq_true_eq,live] using h
theorem seen : used s ls := by
  have h : ls.all (fun l => l.all (fun i => decide (i ∈ s)))=true := by decide
  simpa only [List.all_eq_true,decide_eq_true_eq,used] using h
theorem ports : fits net label ls=true := by decide
theorem route : directions s vs (bundle s (fun _ => 0) ls)=true := by decide
theorem certificate :
    live net dots ∧ dots.length+zips.length=2*s.length ∧ value label dots zips s=1 ∧
    Proper net (recoverColor label s (fun _ => 0) vs ls) :=
  AtEdge.sound present (by decide) seen ports route
#print axioms certificate
end Witness
"""


def pack():
    plan=(BASE/"cuts-plan.json").read_bytes()
    check(sha(plan)=="08c3e708c1b94fb9fabda26a89d1f201ab13e35af15dd8c3356c9fc16483504f","plan changed")
    frozen=json.loads((BASE/"cuts.json").read_bytes())
    extra=[]
    queue=[]
    out=[]
    for (meta,g),locked,row in zip(inputs(),json.loads(plan)["items"],frozen["trials"],strict=True):
        check(meta==locked and (meta["floor"],meta["sample"])==(row["floor"],row["sample"]),
              "wrong input")
        u=movie(g,row["steps"])
        tag=f'{row["floor"]}-{row["sample"]:02}'
        if row["status"]=="cap":
            t=system(u,u)
            check(12<u.seeds<=14,"not an extra test")
            group=list(sectors(t,limit=(1<<14)-1))
            info=dict(tag=tag,free=u.seeds,groups=len(group),
                      focus=judge(u,first(t,group)),rarest=judge(u,rarest(t,group)))
            extra.append(info)
        else:
            check(row["status"]=="scored","no complete film")
            info=row
        used={}
        for name in ("focus","rarest"):
            if info[name]["status"]=="one":
                used.setdefault(tuple(sorted(info[name]["dots"])),[]).append(name)
        check(used,"no dots")
        for q,methods in sorted(used.items()):
            for k in (1,2,3):
                route,calls=isolate(u,q,k)
                if route is not None:
                    break
            check(route is not None,"no route for "+tag)
            src=proof(g,u,q,route)
            out.append(dict(tag=tag,methods=methods,stage=row["status"],dots=list(q),
                            width=k,route=list(route),digest=sha(src.encode())))
            queue.append((tag,src))
    return dict(extra=extra,certificates=out),queue


def verify(pair):
    label,src=pair
    try:
        run(src)
    except Exception as exc:
        raise RuntimeError(label+" "+sha(src.encode())) from exc
    return label


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--write",action="store_true",help="first creation only")
    p.add_argument("--lean",action="store_true")
    p.add_argument("--jobs",type=int,choices=range(1,5),default=1)
    p.add_argument("--show",type=int,help="print one source by zero-based index")
    a=p.parse_args()
    result,queue=pack()
    file=BASE/"cuts-witnesses.json"
    if a.show is not None:
        print(queue[a.show][1],end="")
        return
    if a.write:
        with file.open("xb") as f:
            f.write((json.dumps(result,separators=(",",":"))+"\n").encode())
    check(json.loads(file.read_bytes())==result,"different verification problem")
    if a.lean:
        with ThreadPoolExecutor(max_workers=a.jobs) as w:
            for i,tag in enumerate(w.map(verify,queue)):
                print(i,tag,"PASS",flush=True)
    print("PASS",len(queue),"inputs",dict(Counter(x["width"]for x in result["certificates"])),
          "Lean" if a.lean else "text only")


if __name__=="__main__":
    main()
