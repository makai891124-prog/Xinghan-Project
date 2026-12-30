"""Reproduce two checks of the five-view inequalities, using only Python 3.10+.

The rotations came from plantri 5.8 with -c5a. The independent finite
enumeration here is not an input to any Lean theorem.
"""
from arc21 import check_sphere, paint, read

EXAMPLES = [
    ("bcdef,afghc,abhid,acije,adjkf,aekgb,bfklh,bglic,chljd,dilke,ejlgf,gkjih",
     0, 2, 4, 10),
    ("bcdef,afghic,abijd,acjke,adklf,aelmgb,bfmnh,bgnoi,bhopjc,cipkd,djple,"
     "ekpqmf,flqng,gmqoh,hnqpi,ioqlkj,lponm", 3, 12, 16, 40),
]


def measure(rotation, x):
    """Count only the four-name rim records. Retain a separate check of exits."""
    graph = read(rotation)
    check_sphere(graph)
    rim = graph[x]
    assert len(rim) == 5
    outside = []
    for i, u in enumerate(rim):
        v = rim[(i+1) % 5]
        z, = (set(graph[u]) & set(graph[v])) - {x}
        outside.append(z)
    names = [v for v in range(len(graph)) if v != x]
    hole = [[names.index(w) for w in graph[v] if w != x] for v in names]
    counts = [0] * 5
    pairs = [[0] * 5 for _ in range(5)]
    exits = 0
    # paint fixes one triangle. Each orbit under colour renaming is counted once.
    for word in paint(hole):
        f = dict(zip(names, word))
        w = [f[v] for v in rim]
        if len(set(w)) < 4:
            exits += 1
            continue
        s, = (i for i in range(5) if w[(i+1) % 5] == w[(i+3) % 5])
        counts[s] += 1
        for i, u in enumerate(outside):
            for j, v in enumerate(outside):
                pairs[i][j] += int(f[u] == f[v])
    return rim, outside, counts, pairs, exits


def verify():
    for rotation, x, k, long_equal, expected_exits in EXAMPLES:
        rim, outside, counts, pairs, exits = measure(rotation, x)
        assert counts == [k] * 5
        assert all(pairs[i][(i+1) % 5] == 0 for i in range(5))
        assert all(pairs[i][(i+2) % 5] == long_equal for i in range(5))
        a, b = pairs[0][1], pairs[1][2]
        c = 3*k - 2*pairs[0][2]
        assert c < 0 or a+b < c
        print("centre", x, "rim", rim, "outside", outside)
        print("counts", counts, "diagonal matches", long_equal, "distances", a, b, c)
        assert exits == expected_exits and exits > 0
        assert sum(1 for _ in paint(read(rotation))) == exits
        print("independent whole-graph check", exits)


if __name__ == "__main__":
    verify()
