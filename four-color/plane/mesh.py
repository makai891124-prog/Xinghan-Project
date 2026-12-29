"""The cyclic neighbour orders of a spherical triangulation, starting at a=0.

The examples were found with plantri 5.8. No generator or input file is
needed to check them. Reconstruct the surface directly from the rotations.
"""
from itertools import pairwise


def check(graph):
    """Check connectedness, two opposite uses of each edge, triangular faces
    and Euler characteristic 2. Each vertex link is the supplied single cycle.
    """
    darts = {}
    for i, row in enumerate(graph):
        if len(row) < 3 or len(set(row)) != len(row) or i in row:
            raise ValueError((i, row))
        for j, k in pairwise(row + row[:1]):
            darts[i, j] = k
    for (i, j), k in darts.items():
        if (j, i) not in darts or darts.get((j, k)) != i or darts.get((k, i)) != j:
            raise ValueError((i, j, k))
    seen = {0}
    todo = [0]
    for i in todo:
        for j in graph[i]:
            if j not in seen:
                todo.append(j)
                seen.add(j)
    if len(graph) != len(seen) or 6 * len(graph) - len(darts) != 12:
        raise ValueError("not a connected spherical triangulation")
    return [(i, j, k) for (i, j), k in darts.items() if i < min(j, k)]


def read(rows):
    graph = [[ord(x) - ord("a") for x in row] for row in rows.split(",")]
    check(graph)
    return graph


def validate(graph, colouring):
    if (len(graph) != len(colouring) or not set(colouring) <= set(range(4))
            or any(colouring[i] == colouring[j] for i, row in enumerate(graph) for j in row)):
        raise ValueError(colouring)


def require(condition, msg="unexpected result"):
    if not condition:
        raise ValueError(msg)
