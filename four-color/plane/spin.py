"""Finite checks of SpinReach and of the extra centre constraint."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from kernel import kernel
from mesh import read, require, validate
from projection import G22, by_masks, component, labels, normalize, orbits
from sides import display, rows

# A sphere specified in plantri 5.8 rotation order. The hole is vertex 10.
H21 = read("bcdef,afghic,abijd,acjkle,adlmnof,aeogb,bfoph,bgpqrsi,bhsjc,"
           "ciskd,djsrtl,dktme,eltun,emuqpo,enpgf,gonqh,hpnur,hqutks,hrkji,kruml,mtrqn")
START = tuple(map(int, "130202021313121313020"))
SQUARE = ((0, 1), (2, 3), (0, 2), (1, 3))


def variants(f):
    for p in permutations(range(4)):
        yield tuple(p[t] if t != 4 else 4 for t in f)


def named(family):
    out = {t for f in family for t in variants(f)}
    require(len(out) == 24 * len(family))
    return out


def reaches(g, f, a, b, pair=(0, 1)):
    return f[a] in pair and b in component(g, f, pair, a)


def avoiding(g, f, z, a, b):
    return any(f[z] not in pair and reaches(g, f, a, b, pair)
               for pair in combinations(range(4), 2))


def flips(g, f):
    # Each move uses just one block. Do not renumber colours between moves.
    for pair in SQUARE:
        seen = set()
        for i, shade in enumerate(f):
            if i in seen or shade not in pair:
                continue
            block = component(g, f, pair, i)
            seen |= block
            t = tuple(sum(pair)-v if k in block else v for k, v in enumerate(f))
            yield pair, sorted(block), t


def search(g, start, stop):
    prev = {start: None}
    todo = [start]
    for f in todo:
        if stop(f):
            path = []
            while f != start:
                pair, block, u = prev[f]
                path.append((pair, block, display(f)))
                f = u
            return path[::-1], set(prev)
        for pair, block, t in flips(g, f):
            if t not in prev:
                todo.append(t)
                prev[t] = (pair, block, f)
    return None, set(prev)


@lru_cache(None)
def layer(word, start):
    # Include all integer levels, in particular the auxiliary level -1.
    row = {start: 1}
    for colour in word:
        x, y = divmod(colour, 2)
        tmp = defaultdict(int)
        for i, v in row.items():
            up = i % 2 == x
            t = v * (i + 2 if up else -i)
            tmp[i] += t
            tmp[i + (1 if up else -1)] += -t if y else t
        row = {i: v for i, v in tmp.items() if v}
    if start == 0:
        require(row.get(0, 0) == kernel(word))
    return row


def batch(g, family, pos):
    # Test the sum as a matrix, and the (0,0) entry on linked rows only.
    total = Counter()
    connected = 0
    active = 0
    for f in family:
        w = tuple(f[k] for k in pos)
        total[w] += 1
        if reaches(g, f, pos[0], pos[-1]):
            active += 1
            connected += layer(w, 0).get(0, 0)
    require(active and connected == len(family))
    for h in range(-3, 4):
        result = defaultdict(int)
        for w, count in total.items():
            for j, a in layer(w, h).items():
                result[j] += a * count
        require({i: v for i, v in result.items() if v} == {h: len(family)})
    return active


def small():
    g, x = G22, 15
    words = labels(g, x)
    classes = set(orbits(g, words))
    require(classes == set(by_masks(words)))
    out = []
    for fam in classes:
        T = named(fam)
        _, reached = search(g, min(T), lambda _: False)
        require(reached == T)
        counts = []
        for i in range(5):
            r = g[x][i:] + g[x][:i]
            for n in range(1, 7):
                counts.append(batch(g, T, (r+r[:1])[:n]))
        out.append((len(T), min(counts), max(counts)))
    print("G22 (labelled class size, min, max)", sorted(out))


def obstacle():
    g, z, a, b = H21, 10, 18, 11
    validate(g, START)
    require(a in g[z] and b in g[z])
    fam = rows(g)
    cl = next(T for T in orbits(g, fam) if normalize(START) in T)
    trace, reached = search(g, START, lambda f: avoiding(g, f, z, a, b))
    require(trace is None and reached == named(cl))
    count = sum(avoiding(g, f, z, a, b) for f in fam)
    print("H21 (all, in given class, successes in all)", len(fam), len(cl), count)
    require(len(fam) == 88 and len(cl) == 6 and count > 0)
    w = tuple(4 if j == z else c for j, c in enumerate(START))
    arc = g[z][g[z].index(a):] + g[z][:g[z].index(a)]
    arc = arc[:arc.index(b)+1]
    trace, _ = search(g, w, lambda f: reaches(g, f, a, b))
    print("arc", arc, "start", display(w), "path", trace)
    require(trace is not None)
    f = tuple(map(int, trace[-1][2])) if trace else w
    rim = {f[k] for k in g[z]}
    print("first link", display(f[k] for k in g[z]), "colours", len(rim))
    require(len(rim) == 4 and len(trace) == 1)

    def stop(f):
        missing = {2, 3} - {f[k] for k in g[z]}
        return bool(missing) and reaches(g, f, a, b)

    path, _ = search(g, w, stop)
    require(len(path) == 4)
    print("linked and refillable path from the same start")
    for pair, block, word in path:
        f = tuple(map(int, word))
        print(pair, block, word, display(f[k] for k in g[z]), reaches(g, f, a, b))
    colour = min({2, 3} - {f[k] for k in g[z]})
    target = f[:z] + (colour,) + f[z+1:]
    validate(g, target)
    require(avoiding(g, target, z, a, b) and target not in reached)
    print("restored", display(target))


if __name__ == "__main__":
    small()
    obstacle()
