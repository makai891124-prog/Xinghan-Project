"""Small independent checks for PENTAGRAM and EDGE-MEMORY. Python >= 3.10.

The ten-point disk was found with plantri 5.8. The rotation data below
stand alone. No example or output of this program is read by Lean.
"""
from collections import Counter

from mesh import check, read, require, validate
from relay import movie, patch


def ports(values):
    return [a ^ b for a, b in zip(values, values[1:] + values[:1])]


def integrated(d):
    x = [0]
    for step in d[:-1]:
        x.append(x[-1] ^ step)
    require(ports(x) == d and 0 not in d)
    return x


def test_fill(d):
    x = integrated(d)
    choices = [[v ^ a for v in x] for a in range(4) if a not in x]
    for row in choices:
        require(ports(row) == d and 0 not in row)
        require(all(len({a, b, c}) == 3 for a, b, c in zip(row, row[1:] + row[:1], d)))
    return choices


def rotate(word, k):
    return word[-k:] + word[:-k]


def star(d):
    return [d[(2*i) % 5] for i in range(5)]


def star_cycle():
    for k in range(5):
        w = rotate([1, 0, 2, 0, 3], 2*k % 5)
        d = ports(w)
        require(not test_fill(d) and test_fill(star(d)) == [rotate([2, 3, 1, 3, 1], k)])
        require(star(star(d)) == d[:1] + d[1:][::-1])


def test_disk():
    graph = read("bcdefg,aghic,abid,acije,adjf,aejhg,afhb,bgfji,bhjdc,dihfe")
    x = 7
    rim = graph[x]
    spare = set(range(10)) - {x}
    hist, words = Counter(), {}
    require(rim == [1, 6, 5, 9, 8])

    def visit(f):
        if len(f) == 9:
            require(set(f) == spare)
            require(all(f[i] != f[j] for i in spare for j in graph[i] if j in spare))
            w = [f[i] for i in rim]
            d = ports(w)
            marks = frozenset(i for i, a in enumerate(d) if d.count(a) == 1)
            require(sorted(Counter(d).values()) == [1, 1, 3])
            require(len(test_fill(d)) == int(len(set(w)) == 3))
            require(len(test_fill(d)) + len(test_fill(star(d))) == 1)
            hist[marks] += 1
            words["".join(str(f[i]) for i in sorted(spare))] = marks
            return
        v = min(spare - set(f))
        for c in sorted(set(range(4)) - {f.get(i) for i in graph[v]}):
            visit({**f, v: c})

    visit({0: 0, 1: 1, 2: 2})  # fix the three names on the triangle abc
    counts = [[hist[frozenset((i, (i+j) % 5))] for i in range(5)] for j in (1, 2)]
    require(counts == [[0, 0, 3, 3, 0], [1, 1, 4, 1, 1]])
    require(words["012323201"] == {0, 2} and words["012132330"] == {1, 3})
    print("h deleted, fixed names on abc", len(words), "adjacent and diagonal", counts)


def flow(data):
    g, x, frames = data["graph"], data["hole"], data["hues"]
    check(g)
    validate(g, data["whole"])
    edges = [(i, j) for i, row in enumerate(g) for j in row if i < j and x not in (i, j)]
    require(len(frames) == 20)
    for f, h in zip(frames, frames[1:] + frames[:1]):
        require(set(f) <= set(range(4)) and len(f) == len(g))
        require(all(f[a] != f[b] for a, b in edges))
        require(all(((a == 2) == (b == 1)) and ((a == 3) == (b == 2))
                    for i, (a, b) in enumerate(zip(f, h)) if i != x))
    out = []
    for i in range(10):
        f, h = frames[i], frames[i+10]
        moved = {v for v in range(len(g)) if v != x and f[v] != h[v]}
        shore = {(v, w) for v, w in edges if (v in moved) != (w in moved)}
        changed = {(v, w) for v, w in edges if f[v] ^ f[w] != h[v] ^ h[w]}
        handed = [(a, b) for v, w in edges for a, b in ((v, w), (w, v)) if f[a] == h[b] == 2]
        for a, b in handed:
            for u, t in ((a, i), (b, i+10)):
                require([frames[j % 20][u] for j in (t-1, t, t+1)] == [3, 2, 1])
        require(shore <= changed)
        out.append((len(moved), len(shore), len(changed), len(handed)))
    print(len(g), "vertices, rows = moved, cut, changed labels, transfers of 2")
    for line in zip(*out):
        print("  ", list(line), "sum", sum(line))
    return out


if __name__ == "__main__":
    star_cycle()
    test_disk()
    a = movie()
    for f, totals in ((a, (25, 85, 100, 5)), (patch(a), (95, 251, 336, 33))):
        require(tuple(map(sum, zip(*flow(f)))) == totals)
    print("PASS. These examples are both four-colourable.")
