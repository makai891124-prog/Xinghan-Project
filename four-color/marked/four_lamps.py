"""Four fixed binary responses suffice for every cofacial insertion in two webs.

The successful plan is determined before independent cell-color checks.
The lower bound uses only parity on the northern triangles (FifteenNeighbors).
Run without options to check the frozen input/output files. No network access.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
import json

from check_moments import cleared, raw, section
from foam import check, faces, forms, indices, reductions, truncated
from moments import coordinates, movie, orient, trace_value, weights
from six import zipper
from sparse import target_bit
from spheres import belts, boundary, dual

HERE = Path(__file__).resolve().parent / "checks"


def potentials(k, codes):
    """Integrate from the north pole. Never overwrite a value on a second visit."""
    ts = belts(4, k)
    edges = sorted(e for t in ts for e in boundary(t) if e[0] < e[1])
    check(len(edges) == len(codes), "bad edge count")
    adj = [[] for _ in range(4*k+2)]
    for e, (i, j) in enumerate(edges):
        adj[i].append((j, e))
        adj[j].append((i, e))
    todo = [4*k]
    ans = {4*k: 0}
    for i in todo:
        for j, e in adj[i]:
            v = ans[i] ^ codes[e]
            if j not in ans:
                ans[j] = v
                todo.append(j)
            check(ans[j] == v, "two paths disagree")
    check(len(ans) == len(adj), "missing face")
    for x, nbrs in enumerate(adj):
        check(len({ans[i] for i, _ in nbrs} | {ans[x]}) == len(nbrs)+1, "distance <= 2")
    patch = list(range(8)) + [4*k]
    check(len({ans[i] for i in patch}) == 9, "missing nine distinct addresses")
    return [ans[i] for i in range(len(adj))]


def lamp(s, v, ds):
    """The top coefficient missing one seed gives its answer to the fourth dot."""
    n = v.seeds
    seeds, rows, _ = forms(v.film)
    extra = [v.labels[e] for e in ds]
    fixed = rows + extra
    check(len(fixed) == 2*n-1 and len(ds) == 3, "grade")
    top = sum(2 << (2*i) for i in range(n))
    terms = truncated(fixed)
    mask = sum(int(top-(1 << (2*i)) in terms) << i for i in range(n))
    check(len(terms) == mask.bit_count(), "unexpected degree")
    bits = [(mask & v.labels[e]).bit_count() % 2 for e in sorted(v.labels)]
    check(all(bits[i] ^ bits[j] ^ bits[k] == 0 for i,j,k in v.net), "odd star")
    for i in range(n):
        q = [2-int(i == j) for j in range(n)]
        check(target_bit(fixed, q) == (mask >> i & 1), "coefficient recurrence")
    # The pinned F4 method uses a different basis and an affine function ring.
    keys, lab, both, d2 = coordinates(v, v)
    p = weights(both)
    check(d2 == 8 and all(bits[e] == trace_value(p, lab, ds+[e], len(keys)-2)
                          for e in v.labels), "affine response")
    return dict(frame=s, dots=ds, factors=extra, mask=mask, bits=bits)


def plan(data):
    base = movie(data["net"], data["film"])
    tr = data["quarter"]
    views = [base, movie(base.net, base.film, tr)]
    E = sorted(base.labels)
    k = len(base.net)//8
    g = dual(belts(4, k))
    check(Counter(g) == Counter(base.net) and E == list(range(12*k)), "web identity")
    check(all(tr[tr[tr[tr[e]]]] == e and tr[tr[e]] != e for e in E), "quarter turn")
    tests = [lamp(s, views[s], ds) for s, ds in data["probes"]]
    check(len(tests) == 4, "four binary probes")
    codes = [sum(t["bits"][e] << i for i,t in enumerate(tests)) for e in E]
    faces0 = faces(base.net)
    pairs = sorted({tuple(sorted(z)) for f in faces0 for z in combinations(f, 2)})
    # Any single half starts by identifying at least two cofacial edges.
    for move, _ in reductions(base.net):
        check(move[0] == "zip" and move[2] != move[3]
              and tuple(sorted(move[2:4])) in pairs, "first forced equality")
    choices = []
    for i,j in pairs:
        check(codes[i] != codes[j], "uncovered pair")
        b = next(indices(codes[i] ^ codes[j]))
        choices.append([i, j, b])
    pots = potentials(k, codes)
    seeds, rows, _ = forms(base.film)
    out = dict(cups=seeds, factors=rows, labels=[base.labels[e] for e in E],
               faces=faces0, lamps=tests, words=codes, potentials=pots, choices=choices)
    return views, out


def verify(views, out):
    """After freezing all decisions, recompute via formal facet sums in F2[p,q,s]."""
    u, _ = views
    cells = [raw(section(v, v)) for v in views]
    for t in out["lamps"]:
        check(all(cleared(cells[t["frame"]], t["dots"]+[e]) == b
                  for e,b in enumerate(t["bits"])), "cell sum before insertion")
    for i,j,b in out["choices"]:
        t = out["lamps"][b]
        f = views[t["frame"]].transform
        h, _ = zipper(u.net, i, j)
        g, first = zipper(u.net, f[i], f[j])
        # The three new names are fixed. This also verifies the chosen orientation.
        check(Counter(orient(tuple(f.get(e, e) for e in a)) for a in h)
              == Counter(map(orient, g)), "new graph not the same")
        w = movie(g, (first,)+u.film)
        dots = [f[e] for e in t["dots"]]
        check(cleared(raw(section(w, w)), dots) == 1, "inserted reading")
    return [len(v) for v in cells]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    inp = json.loads((HERE/"lamp-input.json").read_bytes())
    check(set(inp) == {"n16", "n24"}, "input set")
    plans = {k: plan(v) for k,v in inp.items()}
    output = {}
    for k,n in (("n16",92),("n24",152)):
        views, out = plans[k]
        check(len(out["choices"]) == n, "lost a pair")
        out["states_for_audit"] = verify(views, out)
        output[k] = out
        print(k, n, sorted(Counter(b for _,_,b in out["choices"]).items()))
    file = HERE/"four-lamps.json"
    exact = (json.dumps(output, separators=(",", ":"))+"\n").encode()
    if args.write:
        file.write_bytes(exact)
    check(file.read_bytes() == exact, "stored result differs")
    print("PASS 240 fourth-dot readings and 244 actual cofacial insertions")


if __name__ == "__main__":
    main()
