"""Small examples for probe.py. No drawing or precoloring is part of the input."""
from itertools import combinations
import json
from probe import Return, from_pairs


def wheel_pair(n: int, k: int = 1):
    """Generalized Petersen graph G(n,k). For k=1 this is the prism."""
    if not (0 < 2*k < n):
        raise ValueError("require 0 < k < n/2")
    return [(i, (i+1) % n) for i in range(n)] + [(i, i+n) for i in range(n)] + [
        (i+n, n+(i+k) % n) for i in range(n)]


def cases() -> dict[str, Return]:
    theta = [(0, 1)]*3
    tetra = list(combinations(range(4), 2))
    half = tetra[1:] + [(0, 4), (1, 4)]
    bridged = half + [(5+i, 5+j) for i, j in half] + [(4, 9)]
    return {
        'empty': Return([]),
        'circle': Return([], circles=1),
        'theta': Return(from_pairs(theta)),
        'tetrahedron': Return(from_pairs(tetra)),
        'triangle_prism': Return(from_pairs(wheel_pair(3))),
        'cube': Return(from_pairs(wheel_pair(4))),
        'pentagon_prism': Return(from_pairs(wheel_pair(5))),
        'dodecahedron': Return(from_pairs(wheel_pair(10, 2))),
        'disjoint_tetrahedra': Return(from_pairs(tetra + [(i+4, j+4) for i, j in tetra])),
        'K33_nonplanar': Return(from_pairs([(i, j) for i in range(3) for j in range(3, 6)])),
        'Petersen_nonplanar': Return(from_pairs(wheel_pair(5, 2))),
        'bridge': Return(from_pairs(bridged)),
        'loops': Return(from_pairs([(0, 0), (1, 1), (0, 1)])),
    }


if __name__ == "__main__":
    print(json.dumps({name: g.record() for name, g in cases().items()}, indent=2))
