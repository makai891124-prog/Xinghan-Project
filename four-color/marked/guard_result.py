"""Check each distinct successful witness in the frozen comparison.

No new search. For a full reconstruction of both paths run guard.py replay.
"""
from __future__ import annotations
import argparse
from collections import Counter
import json
from certificates import run, source
from guard import DIR, cases, check, key, lock, pack, relabel, sha


def load():
    plan = lock()
    check((DIR/"guard-plan.json").read_bytes() == pack(plan), "plan mismatch")
    rows = json.loads((DIR/"guard.json").read_bytes())
    return zip(cases(), plan["items"], rows, strict=True)


def witnesses():
    # Deduplicate the actual generated text, not the number of circles or of dots.
    for (tag, g), item, row in load():
        check(tag == item["tag"] == row["tag"], "wrong graph")
        v = relabel(g, item["seed"], item["mirror"])
        check(key(v) == item["key"], "changed input")
        seen = {}
        for arm in ("old", "new"):
            result = row[arm]
            check((result["status"] == "hit") == bool(result.get("solution")), "status")
            if result["status"] == "hit":
                text = source(v, result["steps"], result["solution"])
                seen.setdefault(text, []).append(arm)
        for text, arms in seen.items():
            yield tag, "+".join(arms), len(v), text


def summary():
    cells, sums = {}, (Counter(), Counter())
    for (tag, _), item, row in load():
        group = tag.rsplit("-", 1)[0]
        pair = (row["old"]["status"], row["new"]["status"])
        cells.setdefault(group, Counter())[pair] += 1
        cells.setdefault("total", Counter())[pair] += 1
        for arm, counts in zip(("old", "new"), sums):
            r = row[arm]
            counts.update(r["counts"])
            counts["alerts"] += len(r["alerts"])
            counts["states"] += r.get("states", 0)
            counts["steps"] += len(r["steps"])
            counts["vertices"] += item["vertices"]
            if r["alerts"]:
                print(tag, arm, r["status"], r["alerts"], r.get("states"))
    for group, c in cells.items():
        print(group, dict(c))
    print("old", dict(sums[0]), "new", dict(sums[1]))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true", help="first creation of the TSV only")
    p.add_argument("--lean", action="store_true", help="run Lean on all unique sources")
    args = p.parse_args()
    summary()
    lines = ["tag\tarm\tvertices\tsha256"]
    old, new = 0, 0
    for tag, arm, n, text in witnesses():
        digest = sha(text.encode())
        lines.append(f"{tag}\t{arm}\t{n}\t{digest}")
        old += int("old" in arm)
        new += int("new" in arm)
        print(tag, arm, digest, run(text) if args.lean else "", flush=True)
    tab = ("\n".join(lines)+"\n").encode()
    file = DIR/"guard-witnesses.tsv"
    if args.write:
        with file.open("xb") as f:
            f.write(tab)
    else:
        check(file.read_bytes() == tab, "changed certificates")
    print("PASS guard", len(lines)-1, "sources", old, "old", new, "new",
          "and kernel checks" if args.lean else "(text only)")


if __name__ == "__main__":
    main()
