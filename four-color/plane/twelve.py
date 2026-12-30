"""A disk with no four-step vertex and twelve transfers. Python 3.10+.

We replace vertex 3 of twenty.py. The numbers 3 and 22 through 41
label the 21 replacement vertices. Repeated masks denote distinct sites.
This tests an extremal example, not an obstruction to four colours.
"""
from itertools import pairwise

from mesh import check, require, validate
from relay import decode, movie, rotations, verify
from transfer import flow

FACES = [
    (29, 0, 40), (29, 40, 34), (28, 33, 10), (28, 37, 33), (28, 36, 30),
    (25, 34, 40), (22, 25, 40), (22, 40, 41), (22, 39, 25), (22, 41, 38),
    (22, 38, 32), (23, 35, 25), (2, 40, 0), (2, 41, 40), (2, 33, 37),
    (2, 10, 33), (2, 37, 31), (2, 38, 41), (2, 31, 38), (28, 10, 11),
    (28, 11, 36), (28, 30, 37), (4, 29, 35), (4, 0, 29), (24, 35, 29),
    (24, 25, 35), (24, 34, 25), (24, 29, 34), (27, 37, 30), (27, 31, 37),
    (27, 30, 36), (3, 36, 32), (3, 32, 38), (3, 31, 27), (3, 27, 36),
    (3, 38, 31), (22, 32, 39), (23, 25, 39), (23, 36, 26), (23, 26, 35),
    (23, 32, 36), (23, 39, 32), (4, 35, 26), (4, 26, 11), (26, 36, 11),
]
MASKS = [
    16657, 17425, 17481, 74825, 133250, 139394, 140424,
    140425, 149650, 278802, 296994, 297090, 297250, 299300,
    299556, 594468, 594500, 594504, 598308, 598600, 297250,
]
WHOLE = "210010230210210131303200133220032322111112"


def build(old):
    faces = [f for f in check(old["graph"]) if 3 not in f] + FACES
    g = rotations(faces, 42)
    x = old["hole"]
    rows = [list(f) + [0]*20 for f in old["hues"]]
    for v, mask in zip([3, *range(22, 42)], MASKS, strict=True):
        for t, row in enumerate(rows):
            row[v] = decode(mask, t)
    data = dict(graph=g, hole=x, rim=old["rim"], outer=old["outer"],
                edges=[(i, j) for i, ns in enumerate(g) for j in ns if i < j and x not in (i, j)],
                hues=rows, whole=list(map(int, WHOLE)))
    verify(data, old)
    for v in range(42):
        if v != x:
            require(all(any(rows[j][v] != 2 for j in range(k, 20, 4)) for k in range(4)))
    return data


def subdivide(old):
    """Put one vertex inside face 0,5,1. Its unique missing colour
    in each frame still obeys both time rules. Parity of T changes."""
    g = old["graph"]
    n = len(g)
    a, b, c = face = next(f for f in check(g) if set(f) == {0, 5, 1})
    faces = [f for f in check(g) if f != face]
    faces.extend((i, j, n) for i, j in pairwise([a, b, c, a]))
    mesh = rotations(faces, n+1)

    def add(row):
        return [*row, 6 - row[a] - row[b] - row[c]]

    whole = add(old["whole"])
    validate(mesh, whole)
    x = old["hole"]
    return dict(graph=mesh, hole=x, rim=old["rim"], outer=old["outer"],
                edges=[(i, j) for i, ns in enumerate(mesh) for j in ns if i < j and x not in (i, j)],
                hues=list(map(add, old["hues"])), whole=whole)


if __name__ == "__main__":
    before = movie()
    after = build(before)
    extra = subdivide(before)
    verify(extra, before)
    require(tuple(map(sum, zip(*flow(after)))) == (68, 276, 318, 12))
    for run, count in ((before, 5), (extra, 6)):
        require(sum(r[-1] for r in flow(run)) == count)
    print("PASS. Same ten records, distinct transfer counts, all three graphs colourable.")
