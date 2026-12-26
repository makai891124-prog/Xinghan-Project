"""Build, check the declaration index and audit axiom dependencies. Python 3.10+."""
from pathlib import Path
import argparse
import re
import subprocess

here = Path(__file__).resolve().parent
reports = here.parent / "checks"
allowed = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


def run(*cmd):
    result = subprocess.run(cmd, cwd=here, encoding="utf-8", errors="replace",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode or "warning:" in result.stdout:
        raise SystemExit(result.stdout or f"Failed: {cmd}")
    return result.stdout


def index():
    entries = []
    for f in sorted(here.glob("*.lean")):
        if f.name == "Audit.lean":
            continue
        text = f.read_text(encoding="utf-8")
        # Supplementary review of the current project's uniform source style.
        code = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
        require(not re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide|bv_decide|"
                              r"run_tac|unsafe)\b|#(?:eval|reduce)\b", code), f"Review {f.name}")
        ns = re.findall(r"^namespace (\S+)$", text, re.M)
        require(len(ns) == 1 or f.name == "Study.lean", f"Check namespace in {f.name}")
        for i, line in enumerate(text.splitlines(), 1):
            match = re.match(r"^(?:theorem|lemma) (\S+)", line)
            if match:
                entries.append((f.name, i, ns[0] + "." + match[1]))
        require(len(re.findall(r"\b(?:theorem|lemma)\b", code)) ==
                sum(name == f.name for name, _, _ in entries), f"Unindexed theorem in {f.name}")
    return entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true", help="refresh audit files after source edits")
    parser.add_argument("--replay", action="store_true", help="replay Study and imports with leanchecker")
    args = parser.parse_args()

    def publish(path, data):
        if args.generate:
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(data.encode("utf-8"))
        require(path.read_text(encoding="utf-8") == data, f"Audit file out of date: {path.name}")

    entries = index()
    names = [n for _, _, n in entries]
    require(bool(names) and len(names) == len(set(names)), "Empty or duplicate declaration list")
    publish(here / "Audit.lean", "import Study\n\n" +
            "".join(f"#print axioms {n}\n" for n in names))
    publish(reports / "proofs.tsv", "file\tline\tdeclaration\n" +
            "".join(f"{f}\t{i}\t{n}\n" for f, i, n in entries))
    v = run("lean", "--version")
    require("version 4.37.1," in v, "Expected Lean 4.37.1")
    print(v.strip(), flush=True)
    print(run("lake", "build").strip(), flush=True)
    actual = run("lake", "env", "lean", "Audit.lean")
    result = {}
    for line in actual.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", line)
        require(match is not None, f"Unexpected audit output: {line}")
        name, items = match.groups()
        axioms = set(items.split(", ")) if items else set()
        require(axioms <= allowed and name not in result, f"Review {name}: {axioms}")
        result[name] = ", ".join(sorted(axioms)) or "none"
    require(set(result) == set(names), "Missing or extra declaration")
    publish(reports / "axioms.tsv", "declaration\taxioms\n" +
            "".join(f"{n}\t{result[n]}\n" for n in names))
    print(f"PASS: {len(names)} declarations (including auxiliary lemmas).", flush=True)
    if args.replay:
        print(run("lake", "env", "leanchecker", "--fresh", "-v", "Study").strip(), flush=True)
        print("PASS: leanchecker --fresh Study", flush=True)


if __name__ == "__main__":
    main()
