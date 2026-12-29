"""Two independent sets of faces on the same 15-face cubic map.

Vertices of the dual triangulation are the faces of the cubic map. Every
column is one unconstrained sign. Propagating signs fixes the entire column.
No graph-colouring search occurs here. See README.md for a hand derivation.
"""
from mesh import read, check, require, validate

MAP = read("bcdefg,aghic,abijd,acjke,adklf,aelmg,afmhb,bgmni,bhnjc,"
           "cinokd,djole,ekomf,flonhg,hmoji,jnmlk")
BAD = (1, 4, 13)    # b, e, n
GOOD = (6, 9, 11)   # g, j, l


def coordinates(g, pins):
    """Signed differences on unmarked edges viewed from each triangle."""
    faces = check(g)
    require(len(pins) == len(set(pins)) and set(pins) < set(range(len(g))))
    require(all(not set(g[i]).intersection(pins) for i in pins), "adjacent pins")
    # Spans in Spanning.lean. Use only edges incident to a pin.
    seen, todo = {0}, [0]
    for i in todo:
        for j in g[i]:
            if (i in pins or j in pins) and j not in seen:
                seen.add(j)
                todo.append(j)
    require(len(seen) == len(g), "marks do not span")
    side = {edge: i for i, tri in enumerate(faces)
            for edge in zip(tri, tri[1:] + tri[:1])}
    # At a triangle with no pin the three cyclic differences coincide.
    # Across an edge they negate each other. A marked triangle has one
    # remaining active edge. Unoriented edges between two such triangles
    # give one independent variable each.
    hub = {i: next(v for v in tri if v in pins)
           for i, tri in enumerate(faces) if set(tri).intersection(pins)}
    active = {i: [] for i in range(len(faces)) if i not in hub}
    variables = []
    for (x, y), i in side.items():
        if x >= y or x in pins or y in pins:
            continue
        j = side[y, x]
        if i in hub and j in hub:
            variables.append({i: 1, j: -1})
        if i in active:
            active[i].append(j)
        if j in active:
            active[j].append(i)
    used = set()
    for root in active:
        if root in used:
            continue
        val, todo = {root: 1}, [root]
        for i in todo:
            used.add(i)
            for j in active[i]:
                if j not in val:
                    val[j] = -val[i]
                    if j not in hub:
                        todo.append(j)
                require(val[j] == -val[i])
        variables.append(val)
    require(sorted(i for v in variables for i in v) == list(range(len(faces))))
    columns = [tuple(sum(val[i] for i in val if hub.get(i) == p) for p in pins)
               for val in variables]
    return columns, variables, side


def evaluate(g, pins, signs):
    cols, variables, side = coordinates(g, pins)
    require(len(signs) == len(variables) and set(signs) <= {-1, 1})
    values = {i: s * v for s, var in zip(signs, variables) for i, v in var.items()}
    flux = {(x, y): values[i] for (x, y), i in side.items()
            if x not in pins and y not in pins}
    require(all(flux[a, b] == -flux[b, a] for a, b in flux))
    rows = [sum(s * c for s, c in zip(signs, r)) for r in zip(*cols)]
    for i, p in enumerate(pins):
        ring = g[p]
        require(rows[i] == sum(flux[x, y] for x, y in zip(ring, ring[1:] + ring[:1])))
    return rows, flux


def read_colour(g, pins, flux):
    # Use 0 for a pin. Propagate indices 0,1,2 on other faces.
    phase = {}
    for i in range(len(g)):
        if i in pins or i in phase:
            continue
        phase[i] = 0
        todo = [i]
        for j in todo:
            for k in g[j]:
                if k not in pins:
                    v = (phase[j] + flux[j, k]) % 3
                    if k not in phase:
                        phase[k] = v
                        todo.append(k)
                    require(phase[k] == v, "path dependence")
    c = [0 if i in pins else 1 + phase[i] for i in range(len(g))]
    validate(g, c)
    return "".join(map(str, c))


def main():
    a = coordinates(MAP, BAD)[0]
    b = coordinates(MAP, GOOD)[0]
    require(a == [(1, 0, -1), (-4, -5, 0)])
    require(b == [(1, 0, -1), (0, -1, 1), (-2, 5, 3)])
    print("b,e,n columns", a)
    # The n row is -s1. It cannot vanish for either nonzero sign mod 3.
    rows, _ = evaluate(MAP, BAD, (1, 1))
    print("b,e,n signs (+,+), sums", rows, "mod 3", [x % 3 for x in rows])
    rows, flux = evaluate(MAP, GOOD, (1, 1, -1))
    require(rows == [3, -6, -3])
    print("g,j,l columns", b)
    print("g,j,l signs (+,+,-), sums", rows, "mod 3", [x % 3 for x in rows])
    print("colours a..o", read_colour(MAP, GOOD, flux))


if __name__ == "__main__":
    main()
