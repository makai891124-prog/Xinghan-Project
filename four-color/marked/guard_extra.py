"""Post-test diagnosis of the two guarded budget stops. Do not replace the primary table."""
import argparse
import json
from certificates import run, source
from directions import project, odd, search, with_disks
from guard import DIR, cases, check, forms, key, pack, relabel, sha
from rescue import replay


def remaining(n, rows, route):
    live = with_disks(n, rows)
    for v in route:
        if v.bit_count() > 1:
            return live
        extra = max(0, 3-sum(odd(a, v) for a in live))
        live = project(live+(v,)*extra, v)
    return ()


def extra(lean):
    plan = json.loads((DIR/"guard-plan.json").read_bytes())["items"]
    runs = json.loads((DIR/"guard.json").read_bytes())
    out = []
    for (tag, g), item, r in zip(cases(), plan, runs, strict=True):
        check(tag == item["tag"] == r["tag"], "case changed")
        a = r["new"]
        if a["status"] == "hit":
            continue
        check(a["status"] == "budget", "unexpected failure")
        v = relabel(g, item["seed"], item["mirror"])
        check(key(v) == item["key"], "input changed")
        film = a["steps"]
        replay(v, film)
        s, fs, _ = forms(film)
        n = len(s)
        axis, single, stop1 = search(n, fs, width=1, limit=16384)
        pair, double, stop2 = search(n, fs, width=2, limit=128)
        check(not stop1 and (axis or pair), "unexpected unresolved diagnostic")
        sol = axis or pair
        residual = remaining(n, fs, sol["route"])
        text = source(v, film, sol)
        digest = sha(text.encode())
        out.append(dict(tag=tag, vertices=len(v), axes=[bool(axis),single,stop1],
                        pairs=[bool(pair),double,stop2], first_mixed_rows=residual,
                        seeds=s, factors=fs, solution=sol, lean_sha256=digest))
        print(tag, out[-1]["axes"], out[-1]["pairs"], residual, digest,
              run(text) if lean else "(text only)", flush=True)
    check(len(out) == 2, "unexpected count")
    return out


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", action="store_true")
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    data = pack(extra(args.lean))
    f = DIR/"guard-extra.json"
    if args.write:
        with f.open("xb") as fp:
            fp.write(data)
    else:
        check(data == f.read_bytes(), "changed diagnostics")
    print("PASS two additional witnesses")
