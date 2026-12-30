"""Check the two exterior identifications in small spherical triangulations."""
from collections import Counter
from itertools import combinations
from mesh import read, require, validate
from projection import by_masks, component, normalize, orbits, switch

G17 = read("bcdef,afghc,abhid,acijke,adklf,aelmgb,bfmnh,bgnoic,chojd,diopk,"
           "djpqle,ekqmf,flqng,gmqpoh,hnpji,jonqk,kpnml")

H17 = read("bcdefg,aghic,abijd,acjke,adklf,aelmg,afmnhb,bgnopi,bhpjc,cipkd,"
           "djpoqle,ekqmf,flqng,gmqoh,hnqkp,hokji,konml")

G26 = read("bcdefg,aghijklc,ablmd,acmne,adnopf,aepqg,afqhb,bgqrsi,bhstj,bituvk,"
           "bjvwl,bkwxmc,clxnd,dmxoe,enxyuzrp,eorqf,fprhg,hqpozs,hrzti,iszuj,"
           "jtzoyv,juywk,kvyxl,lwyonm,oxwvu,outsr")


def rows(g):
    # Choose the next vertex by its number of neighbours already assigned.
    # Fix the colours on the first triangle.
    n = len(g)
    x = max(range(n), key=lambda i: len(g[i]))
    order = [x, *g[x][:2]]
    require(order[1] in g[order[2]])
    while len(order) < n:
        rest = set(range(n)) - set(order)
        order.append(max(rest, key=lambda i: (len(set(g[i]) & set(order)), len(g[i]), -i)))
    word = [-1] * n
    for j, i in enumerate(order[:3]):
        word[i] = j

    def extend(k):
        if k == n:
            yield normalize(word)
            return
        i = order[k]
        avoid = {word[j] for j in g[i]}
        for c in range(4):
            if c not in avoid:
                word[i] = c
                yield from extend(k+1)
        word[i] = -1

    return set(extend(3))


def start(row, i):
    k = row.index(i)
    return row[k:] + row[:k]


def trials(g):
    # Use the two end positions if three slots remain on the second side.
    # In a more general graph one needs to select a nonedge explicitly.
    for x, row in enumerate(g):
        if len(row) != 5:
            continue
        six = {j for j in row if len(g[j]) == 6}
        for i in row:
            _, b, c, d, a = start(row, i)
            other = start(g[i], x)
            if len(other) == 5:
                _, aa, e, l, bb = other
                h = e
            elif i in six and len(six) >= 3 and ({a, b} & six):
                _, aa, e, l, h, bb = other
            else:
                continue
            require(aa == a and bb == b and b not in g[a] and h not in g[e])
            yield x, i, a, b, c, d, e, h, l


def fits(f, trial):
    _, _, a, b, _, _, e, h, _ = trial
    return f[a] == f[b] and f[e] == f[h]


def passing(f, trials):
    return [s for s in trials if fits(f, s)]


def investigate(g):
    family = rows(g)
    tests = list(trials(g))
    for f in family:
        validate(g, f)
        for x, i, a, b, c, d, e, h, l in passing(f, tests):
            require({f[c], f[d]} != {f[e], f[l]})
    missed = {f for f in family if not passing(f, tests)}
    counts = [sum(fits(f, t) for f in family) for t in tests]
    classes = set(orbits(g, family))
    require(classes == set(by_masks(family)))
    print("rows, trials, missed", len(family), len(tests), len(missed))
    print("min / max hits per trial", min(counts), max(counts))
    print("classes by (size, missed therein)", sorted(Counter(
          (len(w), len(missed & w)) for w in classes).items()))
    return family, tests, missed, classes


def moves(g, f):
    for pair in combinations(range(4), 2):
        seen = set()
        for i, shade in enumerate(f):
            if i in seen or shade not in pair:
                continue
            block = component(g, f, pair, i)
            seen |= block
            t = switch(f, pair, block)
            validate(g, t)
            yield pair, sorted(block), t


def display(f):
    return "".join(map(str, f))


def distances(g, missed, tests):
    need_two = []
    for f in sorted(missed):
        if all(t in missed for _, _, t in moves(g, f)):
            need_two.append(f)
    print("one / two switches", len(missed)-len(need_two), len(need_two))
    for f in need_two:
        result = next((p, u, t, q, v, r) for p, u, t in moves(g, f)
                      for q, v, r in moves(g, t) if r not in missed)
        p, u, t, q, v, r = result
        trial = passing(r, tests)[0]
        print(display(f), p, u, display(t), q, v, display(r), trial[:2])
    return len(need_two)


def outside(g, trial, family):
    # Independent backtracking after identifying vertices.
    x, i, a, b, c, d, e, h, l = trial
    ix = {k: {b: a, h: e}.get(k, k) for k in range(len(g)) if k not in (x, i)}
    adj = {k: set() for k in ix.values()}
    for k in ix:
        for j in g[k]:
            if j in ix:
                require(ix[k] != ix[j])
                adj[ix[k]].add(ix[j])
    queue = [a, c, d]
    require(all(j in adj[k] for j, k in combinations(queue, 2)))
    while len(queue) != len(adj):
        queue.append(max(set(adj)-set(queue), key=lambda k: (len(adj[k] & set(queue)), -k)))
    f = {}
    scores = Counter()
    filled = set()

    def visit(depth):
        if depth != len(queue):
            k = queue[depth]
            avoid = {f[j] for j in adj[k] if j in f}
            for v in range(4):
                if v not in avoid:
                    f[k] = v
                    visit(depth+1)
                    del f[k]
            return
        # x and i still have 16 arbitrary labels in the exterior definition.
        scores["outside"] += 16
        if (f[c] ^ f[d] ^ f[e] ^ f[l]) & 1:
            scores["L"] += 32
        for k, key in ((e, "M(e)"), (l, "M(l)")):
            if f[a] == f[k] and (f[c] ^ f[d]) & 1:
                scores[key] += 32
        row = [f[ix[k]] if k in ix else -1 for k in range(len(g))]
        row[x], = set(range(4)) - {f[a], f[c], f[d]}
        for u in {f[c], f[d]} - {f[e], f[l]}:
            row[i] = u
            validate(g, row)
            filled.add(normalize(row))

    visit(0)
    require(filled == {f for f in family if fits(f, trial)})
    print("test", trial, "outside L M(e) M(l) hits", [scores[k] for k in
          ("outside", "L", "M(e)", "M(l)")], len(filled))


if __name__ == "__main__":
    family, tests, missed, classes = investigate(G26)
    require((len(family), len(tests), len(missed)) == (832, 40, 32))
    require(sorted((len(w), len(w & missed)) for w in classes)
            == [(16, 0), (16, 0), (800, 32)])
    require(distances(G26, missed, tests) == 2)
    outside(G26, tests[0], family)
    family, tests, missed, classes = investigate(G17)
    require((len(family), len(tests), len(missed)) == (16, 38, 0))
    outside(G17, next(t for t in tests if len(G17[t[1]]) == 6), family)
    trial = (1, 6, 0, 7, 8, 2, 5, 13, 12)
    word = tuple(map(int, "01232120310301322"))
    require(trial in trials(H17) and fits(word, trial))
    validate(H17, word)
    require(len({word[j] for j in (8, 2, 5, 12)}) == 4 and word[12] == word[0])
    outside(H17, trial, rows(H17))
