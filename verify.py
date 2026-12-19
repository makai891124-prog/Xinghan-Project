"""Check the publication and optionally run all finite tests. Python 3.10+, stdlib only."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent

def verify(path, sha):
    if hashlib.sha256(path.read_bytes()).hexdigest() != sha:
        raise SystemExit(f"Checksum mismatch: {path.relative_to(root)}")

def check_file(path):
    rows = path.read_text(encoding="utf-8-sig").splitlines()
    for row in rows:
        sha, name = row.split(None,1)
        verify(path.parent / name.strip(), sha)
    print("OK", path.relative_to(root), len(rows), flush=True)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--examples", action="store_true", help="run the nine Python experiment and controller scripts")
    args = p.parse_args()
    if (root/"SHA256SUMS.txt").exists():
        check_file(root/"SHA256SUMS.txt")
    for part in sorted((root/"reports").glob("*/SHA256SUMS.txt")):
        check_file(part)
    sources = json.loads((root/"reports/01/source/sources.json").read_text(encoding="utf-8-sig"))
    for _, name, _, sha in sources:
        verify(root/"originals"/name, sha)
    catalog = json.loads((root/"catalog.json").read_text(encoding="utf-8"))
    for row in catalog:
        verify(root/row["file"], row["sha256"])
    print("OK", len(sources), "primary documents,",len(catalog),"volumes,",sum(r['pages'] for r in catalog),"report pages.",flush=True)
    arithmetic = root / "arithmetic"
    if (arithmetic/"catalog.json").exists():
        reports = json.loads((arithmetic/"catalog.json").read_text(encoding="utf-8"))
        for report in reports:
            verify(arithmetic/report["file"], report["sha256"])
        subprocess.run([sys.executable,"-B","-X","utf8",str(arithmetic/"verify.py"),"--manifest"],check=True)
        print("OK",len(reports),"arithmetic reports,",sum(r["pages"] for r in reports),"pages.",flush=True)
    if args.examples:
        tests = sorted((root/"reports").glob("*/source/*.py"))
        for script in tests:
            print("Running",script.relative_to(root),flush=True)
            subprocess.run([sys.executable,"-X","utf8",str(script)],cwd=script.parent.parent,check=True)
        print("OK",len(tests),"finite experiments / controller tests")
    print("To check Lean proofs, run the verifier in the corresponding Lean directory.")

if __name__ == "__main__":
    main()
