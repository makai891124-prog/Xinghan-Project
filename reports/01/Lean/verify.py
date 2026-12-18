"""Rebuild, compare the statement index, and check every printed axiom dependency."""
from pathlib import Path
import re
import subprocess

here = Path(__file__).resolve().parent

def run(*cmd):
    result = subprocess.run(cmd, cwd=here, encoding="utf-8", errors="replace",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="")
    result.check_returncode()
    return result.stdout

def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)

version = run("lake", "env", "lean", "--version")
require("version 4.36.0" in version, "Unexpected Lean version")
names = set()
for p in sorted(here.glob("*.lean")):
    source = p.read_text(encoding="utf-8-sig")
    require(not re.search(r"\b(sorry|admit|sorryAx|native_decide|axiom|unsafe)\b",
                          re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S)),
            f"Review source {p.name}")
    ns = ""
    for line in source.splitlines():
        if line.startswith("namespace "):
            ns = line.split()[1]
        elif line.startswith("theorem "):
            names.add(ns + "." + line.split()[1])
audit = (here / "Audit.lean").read_text(encoding="utf-8-sig")
requests = re.findall(r"^#print axioms ([\w.]+)$", audit, flags=re.M)
require(names == set(requests) and len(names) == len(requests) == 48, "Incomplete index")
run("lake", "build")
result = run("lake", "env", "lean", "Audit.lean")
allowed = {"propext", "Classical.choice", "Quot.sound"}
found = set()
for line in result.splitlines():
    m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
    if m:
        found.add(m.group(1))
        if m.group(2):
            require(set(m.group(2).split(", ")) <= allowed, line)
require(names == found, "Missing audit output")
print("PASS: all 48 declarations checked with the installed Lean kernel.")
