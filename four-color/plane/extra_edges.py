"""Exact small examples for the extra edge test. See SPANNING.md.
All checks use Python integers. Nothing in the Lean proof uses these cases.
"""
from collections import Counter
from kempe17 import readings
from spanning import edges, flood, read, require, span_sum, thirds, validate

MIXED = read("bcdef,afghijc,abjd,acje,adjklmf,aemngb,bfnh,bgnkoi,bhoj,"
             "biokedc,ejohnl,eknm,elnf,fmlkhg,hkji")
FIVE = read("bcdef,afghijc,abjkd,ackle,adlmf,aemgb,bfmnh,bgnoi,bhopj,"
            "bipkc,cjpld,dkponme,elngf,gmloh,hnlpi,iolkj")
EVEN = read("bcdefg,aghic,abijd,acjke,adklf,aelmg,afmnhb,bgnopi,bhpjc,"
            "cipkd,djpoqle,ekqmf,flqng,gmqoh,hnqkp,hokji,konml")


def groups(g, x, i):
    off = [[w for w in r if {v, w} != {x, i}] for v, r in enumerate(g)]
    require(i in g[x] and x in g[i])
    return Counter(tuple(j for j, c in enumerate(f) if c == f[x])
                   for f in readings(off) if f[x] == f[i])


def coarse(g):
    totals = []
    for x, i in sorted(edges(g)):
        if 5 not in (len(g[x]), len(g[i])):
            continue
        k = groups(g, x, i)
        totals.append(sum(k.values()))
        if (x, i) == (0, 1):
            print("order", len(g), "edge 0--1, counts without permutations", sorted(k.items()))
            require(any(c % 3 for c in k.values()))
    print("totals", totals)
    require(totals and all(c != 0 and c % 3 == 0 for c in totals))


def precise():
    g, x, i, a, b = EVEN, 1, 6, 0, 7
    require(set(g[x]) & set(g[i]) == {a, b})
    masks = groups(g, x, i)
    require(len(masks) == 7)
    e = edges(g)
    pair = {0, 1}
    print("K    rows   same   connected-even   connected-odd")
    for k, v in sorted(masks.items()):
        records = list(thirds(g, k, b))
        hit = [f for f in records if f[a] in pair and b in flood(f, e, a, pair)]
        n = sum(f[a] == 0 for f in hit)
        same = sum(f[a] == 0 for f in records)
        print(k, len(records), same, n, len(hit) - n)
        require(len(records) == 2*v == 12 and same == 4 and len(hit) == 2*n and n > 0)

    k = (1, 3, 6, 11, 14)
    j, l = 8, 13
    require(j in g[b] and l in g[b] and l not in g[j] and j not in k and l not in k)
    aux = [r[:] for r in g]
    aux[j].append(l)
    aux[l].append(j)
    original, total = span_sum(g, k, b), span_sum(aux, k, b)
    records = list(thirds(aux, k, b))
    print("before/after sum", original, total, "after mod 3", total % 3)
    require(original == -2820 and total == -4400 and len(records) == 4)
    require(set(records) == {f for f in thirds(g, k, b) if f[j] != f[l]})
    repaired = 0
    for f in records:
        if f[a] not in pair or b not in flood(f, edges(aux), a, pair):
            continue
        require(b in flood(f, e, a, pair))
        block = flood(f, e - {(x, i)}, i, {2, 3})
        require(x not in block)
        new = tuple(5-c if v in block else c for v, c in enumerate(f))
        validate(g, new)
        print("patch", "".join(map(str, f)), sorted(block), "->", "".join(map(str, new)))
        repaired += 1
    require(repaired > 0)


if __name__ == "__main__":
    coarse(MIXED)
    coarse(FIVE)
    precise()
