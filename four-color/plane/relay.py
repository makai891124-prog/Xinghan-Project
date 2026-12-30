"""Two twenty-step examples whose five rim and five outer records coincide.

Build the second disk explicitly using triangles, then check the cyclic
orders of neighbours, the two movies, the full colouring and the directed
implication graph. Python 3.10+, standard library only.
"""
from collections import deque
from itertools import pairwise

from mesh import check, require, validate
from twenty import movie

# Work in the hole left by deleting vertex 3 from the first sphere.
# Non-negative (i, mask) inserts a new vertex after position i on the
# current boundary. Its bit t says it uses colour 2 in frame t.
# (i, -1) forms a triangular ear centred at position i.
PATCH = [
    (0, 598600), (1, 297250), (3, -1), (1, 148625), (3, -1),
    (1, -1), (1, 8738), (1, -1), (4, 149650), (4, 561700),
    (4, -1), (5, 74825), (5, -1), (4, -1), (4, 131618),
    (4, -1), (2, 33314), (3, 599108), (5, -1), (2, 149769),
    (4, -1), (2, -1), (2, 299152), (2, -1), (3, -1),
    (2, 74825), (4, -1), (1, 148553), (1, -1), (3, 526480),
    (0, -1), (2, 299554), (4, -1), (3, 526596), (0, -1),
    (0, -1),
]
WHOLE = "20103123123203020312130210013001231102"


def rotations(faces, n):
    """Recover a single cyclic link at every vertex, in the given orientation."""
    darts = [{} for _ in range(n)]
    for a, b, c in faces:
        for v, j, k in [(a, b, c), (b, c, a), (c, a, b)]:
            require(j not in darts[v])
            darts[v][j] = k
    graph = []
    for link in darts:
        path = [min(link)]
        for _ in range(len(link) - 1):
            path.append(link[path[-1]])
        require(set(path) == set(link) and link[path[-1]] == path[0])
        graph.append(path)
    require(len(check(graph)) == len(faces))
    return graph


def decode(mask, t):
    bit = lambda j: (mask >> (j % 20)) & 1
    require(bit(t-1) + bit(t) + bit(t+1) <= 1)
    return 1 if bit(t-1) else 2 if bit(t) else 3 if bit(t+1) else 0


def patch(old):
    faces = [f for f in check(old["graph"]) if 3 not in f]
    ring = list(old["graph"][3])
    rows = [list(row) for row in old["hues"]]
    for i, mask in PATCH:
        size = len(ring)
        require(0 <= i < size and size >= 3)
        a, b, c = ring[i-1], ring[i], ring[(i+1) % size]
        if mask < 0:
            require(size >= 4)
            faces.append((a, b, c))
            ring.pop(i)
        else:
            w = len(rows[0])
            faces.append((b, c, w))
            ring.insert(i+1, w)
            for t, row in enumerate(rows):
                row.append(decode(mask, t))
    require(len(ring) == 3)
    faces.append(tuple(ring))
    # Reuse number 3 for the final inserted vertex.
    n = len(rows[0]) - 1
    require(all(3 not in f for f in faces))
    faces = [tuple(3 if x == n else x for x in f) for f in faces]
    for row in rows:
        row[3] = row.pop()
    graph = rotations(faces, n)
    whole = list(map(int, WHOLE))
    validate(graph, whole)
    hole = old["hole"]
    edges = [(i, j) for i, ns in enumerate(graph) for j in ns if i < j and hole not in (i, j)]
    return dict(graph=graph, hole=hole, rim=old["rim"], outer=old["outer"],
                edges=edges, hues=rows, whole=whole)


def allows(old, new):
    return ((old == 2) == (new == 1)) and ((old == 3) == (new == 2))


def verify(data, base):
    g, x, rim = data["graph"], data["hole"], data["rim"]
    check(g)
    validate(g, data["whole"])
    require(set(g[x]) == set(rim) and len(rim) == len(set(rim)) == 5)
    for i, v in enumerate(rim):
        w = rim[(i+1) % 5]
        require(w in g[v])
        require(set(g[v]).intersection(g[w]) == {x, data["outer"][i]})
    rows = data["hues"]
    require(len(rows) == 20)
    for t, a in enumerate(rows):
        b = rows[(t+1) % 20]
        require(len(a) == len(g) and set(a) == set(range(4)))
        require(all(a[i] != a[j] for i, j in data["edges"]))
        require(all(allows(a[v], b[v]) for v in range(len(g)) if v != x))
        require([a[rim[(2*t+i) % 5]] for i in range(5)] == [1, 0, 2, 0, 3])
        require(all(a[v] == base["hues"][t][v] for v in rim + data["outer"]))


def implications(data):
    rows, g, x = data["hues"], data["graph"], data["hole"]
    arrows = {}
    for t, a in enumerate(rows):
        for v in range(len(g)):
            if v == x:
                continue
            nbr = [(t, j) for j in g[v] if j != x and a[v] == rows[(t+10) % 20][j]]
            if not allows(a[v], rows[(t+11) % 20][v]):
                nbr.append(((t+1) % 20, v))
            if not allows(rows[(t+9) % 20][v], a[v]):
                nbr.append(((t-1) % 20, v))
            arrows[t, v] = sorted(nbr)
    for (t, v), targets in arrows.items():
        for r, w in targets:
            require(((t+10) % 20, v) in arrows[(r+10) % 20, w])
            require(rows[t][v] != rows[(t+10) % 20][v])
            require(rows[r][w] != rows[(r+10) % 20][w])
            require(v not in data["rim"] + data["outer"])
            require(w not in data["rim"] + data["outer"])
    return arrows


def to_opposite(arrows, start, fixed=False):
    t, v = start
    stop = (t+10) % 20, v
    queue = deque([start])
    previous = {start: None}
    while queue:
        a = queue.popleft()
        if a == stop:
            path = []
            while a is not None:
                path.append(a)
                a = previous[a]
            return path[::-1]
        for b in arrows[a]:
            if b not in previous and (not fixed or b[1] == v):
                previous[b] = a
                queue.append(b)
    return []


def signed_steps(path):
    delta = [(b[0]-a[0]+10) % 20 - 10 for a, b in pairwise(path)]
    require(all(abs(i) <= 1 for i in delta) and sum(delta) % 20 == 10)
    return sum(delta), delta.count(0)


def audit(data, base):
    verify(data, base)
    arrows = implications(data)
    vertical = {a[1] for a in arrows if to_opposite(arrows, a, True)}
    paths = {a: to_opposite(arrows, a) for a in arrows}
    choices = [(len(p)+len(q), p, q) for (t, v), p in paths.items()
               if t < 10 and p and (q := paths[(t+10) % 20, v])]
    _, p, q = min(choices)
    print("Vertices", len(data["graph"]), "degrees below 5",
          [v for v, g in enumerate(data["graph"]) if len(g) < 5])
    print("Through one vertex only", sorted(vertical), "pairs", len(choices))
    for path in (p, q):
        print("  (net time, spatial steps)", signed_steps(path), path)
    return vertical, p, q


if __name__ == "__main__":
    original = movie()
    second = patch(original)
    require(audit(original, original)[0] == {3})
    single, p, q = audit(second, original)
    require(not single and all(signed_steps(path)[1] > 0 for path in (p, q)))
    print("PASS. Both full graphs admit the supplied colourings.")
