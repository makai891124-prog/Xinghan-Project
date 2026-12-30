"""Check the triads and locate extra Kempe moves on the 22-vertex disk.

The graph and records are from twenty.py. No search across planar graphs.
"""
from itertools import combinations

from mesh import require
from twenty import movie


def components(data, row):
    """All connected components in each of the six pairs of colours."""
    graph, hole = data["graph"], data["hole"]
    for pair in combinations(range(4), 2):
        todo = {v for v in range(len(row)) if v != hole and row[v] in pair}
        while todo:
            queue = [todo.pop()]
            for a in queue:
                for b in graph[a]:
                    if b in todo:
                        todo.remove(b)
                        queue.append(b)
            yield pair, sorted(queue)


def islands(data, row):
    rim = set(data["rim"])
    return [(pair, block) for pair, block in components(data, row)
            if rim.isdisjoint(block)]


def swap(data, row, pair, block):
    require((pair, block) in list(components(data, row)))
    out = list(row)
    for v in block:
        out[v] = sum(pair) - row[v]
    require(all(out[a] != out[b] for a, b in data["edges"]))
    return out


def rim(data, row):
    return ''.join(str(row[v]) for v in data["rim"])


def check_trade(data, t):
    centre = 3
    before, after = data["hues"][t], data["hues"][t+10]
    left, = set(data["changes"][(t-1) % 20]) - {centre}
    right, = set(data["changes"][t+1]) - {centre}
    require(left != right)
    require({left, right} <= set(data["graph"][centre]))
    sites = (centre, left, right)
    a = ''.join(str(before[v]) for v in sites)
    b = ''.join(str(after[v]) for v in sites)
    require((a,b) in (("310", "103"), ("103", "310")))
    return sites, a, b


def main():
    data = movie()
    for t in range(0, 10, 2):
        v, a, b = check_trade(data, t)
        print(t, t+10, v, a, "->", b)
    rows = data["hues"]
    # At the first comparison there is even a third completion at fixed outer sites.
    row = rows[0]
    free = islands(data, row)
    require(free == [((0, 2), [0, 2, 4, 11, 18]), ((0, 3), [0, 3, 5, 11, 13])])
    third = swap(data, row, *free[1])
    require(all(third[v] == row[v] for v in data["rim"] + data["outer"]))
    require(third != row and third != rows[10])
    # Count only exact matches with the prediction of the small-fibre hypothesis.
    fits = [t for t, colours in enumerate(rows)
            if islands(data, colours) == ([((0, 2), data["changes"][t])] if t % 2 else [])]
    require(fits == [1, 2, 3, 5, 6, 7, 11, 12, 13, 15, 16, 17])
    print("Matching layers in this example:", fits)
    # The other move at time zero changes the outer sites and opens the rim.
    step = swap(data, row, *free[0])
    done = swap(data, step, (1, 2), [0, 1, 6, 10, 11, 12, 14, 15, 20])
    print("Rim:", rim(data, row), rim(data, step), rim(data, done))
    require(rim(data, row) == rim(data, step) == "10203")
    require(rim(data, done) == "10103")
    done[data["hole"]] = 2
    require(all(done[v] != done[w] for v, ns in enumerate(data["graph"]) for w in ns))
    print("All vertices:", ''.join(map(str, done)))


if __name__ == "__main__":
    main()
