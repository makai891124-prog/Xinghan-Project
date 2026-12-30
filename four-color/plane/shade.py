"""Twenty layers, with integer edge costs and colour loads. Uses no graph search."""
from itertools import combinations

from mesh import require
from twenty import movie


def counts(data, row):
    graph = data["graph"]
    hole = data["hole"]
    cost = {}
    vol = []
    for i in range(4):
        vol.append(sum(len(ns) - 2 - int(hole in ns)
                       for v, ns in enumerate(graph) if v != hole and row[v] == i))
    for i, j in combinations(range(4), 2):
        n = sum(v != hole and col in (i, j) for v, col in enumerate(row))
        e = sum({row[a], row[b]} == {i, j} for a, b in data["edges"])
        cost[i, j] = n - e
    for i in range(4):
        require(sum(c for pair, c in cost.items() if i in pair) == len(graph) - 1 - vol[i])
    return cost, vol


def audit():
    data = movie()
    rows = data["hues"]
    graph = data["graph"]
    n = len(graph) - 1
    require(len(rows) == 20)
    results = [counts(data, row) for row in rows]
    misses = []
    print(" t  stays2   V2    expected    e02    e12    e23")
    for t, (e, v) in enumerate(results):
        f, g = rows[t], rows[(t+10) % 20]
        r = all((c == 2) == (g[i] == 2) for i, c in enumerate(f) if i != data["hole"])
        nxt, w = results[(t+1) % 20]
        require(v[3] == w[2])
        require(v[2] + w[2] + 2*e[2, 3] == 2*n - 5)
        require(e[0, 2] + e[1, 2] + nxt[2, 3] + nxt[0, 2] == 5)
        pred = n - (3 if r else 4)
        print(f"{t:2d}  {str(r):6s}   {v[2]:2d}       {pred:2d}"
              f"     {e[0,2]:2d}     {e[1,2]:2d}     {e[2,3]:2d}")
        if pred != v[2]:
            misses.append(t)
    require(misses == [9, 19])
    print("Misses if the stronger hypotheses were imposed:", misses)


if __name__ == "__main__":
    audit()
