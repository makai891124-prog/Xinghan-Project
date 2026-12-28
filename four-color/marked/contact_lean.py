"""Emit all eleven algebraic inputs against one fixed physical vertex/edge list."""
from __future__ import annotations
import argparse
from pathlib import Path
from certificates import array,run
from contact import blocks, coordinates, digits, DIR, weights
from foam import check,indices
import hashlib


def perms(i):
    return ('0','1','(.exp .a)','(.exp .b)')[i]

def pword(q):
    w=".nil"
    for e in reversed(q):
        w=f"(.cons {e} {w})"
    return w

def cloud(u):
    keys,lab,rows,d=coordinates(u,u)
    p=weights(rows)
    n=len(keys)-2
    body=',\n  '.join(f"({pword(digits(i,n))},{perms(p[i])})"for i in sorted(p))
    return n,'[\n  '+body+']'

def lkind(s):
    if s in ('N','0','3'):
        return {'N':'.silent','0':'.zero','3':'.three'}[s]
    num={1:'.one',2:'.two'}[int(s[0])]
    p={'*':'none','A':'(some .z)','B':'(some .a)','C':'(some .b)'}[s[1]]
    return f"({num} {p})"


def render(u,k):
    keys,lab,rows,d=coordinates(u,u)
    n,l=cloud(u)
    a=len(rows)//2
    check(rows[:a]==rows[a:],"not a double")
    z=rows[:a]
    check(rows and sorted(lab)==list(range(len(lab))),"noncontiguous edge names")
    check(3*(n+2)-len(z)==k.degree and d==2*k.degree,"wrong dot count")
    check(all(lab[e]==1<<j for j,e in enumerate(keys)),"not physical coordinates")
    net="["+ ",".join(str(tuple(t)) for t in u.net) +"]"
    return f"""import FifteenContactNet
namespace Witness
open Xinghan.Marked Xinghan.Marked.Contact
set_option maxHeartbeats 128000000
set_option maxRecDepth 24000
def net : List (Star Nat) := {net}
def tags : List (List Nat) := {array(indices(lab[e]) for e in sorted(lab))}
def lab (i : Nat) := tags[i]?.getD []
def rim := (edges net).map lab
def rows : List (List Nat) := {array(indices(i) for i in z)}
def poly : Cloud {n} := {l}
theorem fit : fits net lab rows = true := by decide
theorem complete : spans {n} rim = true := by decide
theorem weight : tabulates poly rows = true := by decide
theorem certificate : fits net lab rows = true ∧
    Law (receipts {n} rows rim) ∧ kind (receipts {n} rows rim) = {lkind(k.kind)} := by
  exact ⟨fit,from_rows (l:=poly) (m:={k.minimum}) complete weight (by decide) (by decide)⟩
#print axioms certificate
end Witness
"""


def collective():
    body=["import FifteenContactIdeal\n\nnamespace Witness\nopen Xinghan.Marked Xinghan.Marked.Contact"]
    match=[]
    cases={}
    for i,u,k in blocks():
        src=render(u,k)
        n=u.seeds-2
        name=f"Example{i}"
        text=src.split("namespace Witness\n",1)[1].split("#print",1)[0]
        body.append(f"namespace {name}\n"+text+f"end {name}")
        match.append(f"  | {lkind(k.kind)} => receipts {n} {name}.rows {name}.rim")
        cases[k.kind]=f"  · exact {name}.certificate.2"
    body.extend(["def sample : Kind → Signal\n"+"\n".join(match),
                 "theorem rich : Rich sample := by\n  intro c\n"
                 "  rcases c with _|_|(_|(_|_|_))|(_|(_|_|_))|_\n"+"\n".join(cases[s] for s in ("N","0","1*","1A","1B","1C","2*","2A","2B","2C","3"))])
    body.append("""theorem certificate : Rich sample ∧
    (∀ I, Graded I → ∃ c, space (sample c) = I ∧ ∀ u, space (sample u) = I → u=c) ∧
    (∀ {A : Type} (f : Kind → A) (codes : List A), (∀ i, f i ∈ codes) →
      Faithful sample Vertex f → 11 ≤ codes.length) ∧
    (∀ {A : Type} (f : Kind → A) (codes : List A), (∀ i, f i ∈ codes) →
      Faithful sample Edge f → 4 ≤ codes.length) := by
  exact ⟨rich, fun _ eq => all_reached rich eq,
               fun _ codes contain h => need_eleven rich h codes contain,
               fun _ codes contain h => need_four rich h codes contain⟩

#print axioms certificate
end Witness
""")
    return "\n\n".join(body)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean",action="store_true")
    p.add_argument("--out",type=Path)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    lines=["origin\tkind\tsha256"]
    for i,u,k in blocks():
        src=render(u,k)
        h=hashlib.sha256(src.encode()).hexdigest()
        lines.append(f"{i}\t{k.kind}\t{h}")
        if args.out:
            args.out.mkdir(exist_ok=True,parents=True)
            (args.out/f"Contact{i}.lean").write_bytes(src.encode())
        print(i,k.kind,h,flush=True)
    check(len(lines)==12,"unexpected number of blocks")
    src=collective()
    if args.out:
        (args.out/"AllContacts.lean").write_bytes(src.encode())
    digest=hashlib.sha256(src.encode()).hexdigest()
    lines.append(f"all\tclasses\t{digest}")
    if args.lean:
        print(run(src),flush=True)
    dst=DIR/"contact-witnesses.tsv"
    data=("\n".join(lines)+"\n").encode()
    if args.write:
        with dst.open("xb") as f:
            f.write(data)
    else:
        check(dst.read_bytes()==data,"changed certificate")
    print("PASS eleven signal summaries", "and kernel checks" if args.lean else "(text only)")


if __name__=="__main__":
    main()
