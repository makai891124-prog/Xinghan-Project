"""Check the Lean build, namespaces, line index and axiom footprint."""
import re, sys, subprocess
from pathlib import Path
here = Path(__file__).resolve().parent
out = here.parent / "source"
def require(b,reason):
    if not b: raise RuntimeError(reason)
def run(*cmd):
    r = subprocess.run(cmd,cwd=here,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                       encoding="utf-8",errors="replace")
    print(r.stdout,end="")
    r.check_returncode()
    return r.stdout

names = []
index = ["module\tline\tdeclaration"]
for f in sorted(here.glob("*.lean")):
    if f.name == "Audit.lean": continue
    s=f.read_text(encoding="utf-8-sig")
    require(not re.search(r"\b(sorry|admit|sorryAx|native_decide|axiom|unsafe)\b",
                          re.sub(r"/-.*?-/|--[^\n]*","",s,flags=re.S)),f"Review {f.name}")
    stack=[]
    for i,line in enumerate(s.splitlines(),1):
        if line.startswith("namespace "): stack.append(line.split()[1])
        elif line.startswith("end "): require(stack.pop()==line.split()[1],line)
        elif line.startswith(("theorem ","lemma ")):
            n=".".join(stack+[line.split()[1]])
            names.append(n)
            index.append(f"{f.name}\t{i}\t{n}")
    require(not stack,f.name)
audit = "import Third\n\n" + "".join("#print axioms "+n+"\n" for n in names)
table = "\n".join(index)+"\n"
if "--generate" in sys.argv:
    (here/"Audit.lean").write_text(audit,encoding="utf-8")
    (out/"proofs.tsv").write_text(table,encoding="utf-8")
require((here/"Audit.lean").read_text(encoding="utf-8-sig")==audit,"Check Audit.lean")
require((out/"proofs.tsv").read_text(encoding="utf-8-sig")==table,"Check proofs.tsv")
v=run("lake","env","lean","--version")
require("version 4.36.0" in v,"Expected Lean 4.36.0")
run("lake","build")
s=run("lake","env","lean","Audit.lean")
found=[]
for line in s.splitlines():
    m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
    if m:
        found.append(m[1])
        if m[2]: require(set(m[2].split(", ")) <= {"propext","Classical.choice","Quot.sound"},line)
require(set(found)==set(names) and len(found)==len(names)==len(set(names)),"Missing declarations")
result=f"PASS: {len(names)} theorems, including auxiliary lemmas, checked."
if "--generate" in sys.argv: (out/"axioms.txt").write_text(v+s+result+"\n",encoding="utf-8")
print(result)

