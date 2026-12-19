"""Finite exact checks for r16red.md. No search over centers or zero data."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def verify_boolean_relation():
    # x, y, z, t occupy bits 0,1,2,3 respectively.
    terms = {2: 1, 4: 1, 8: 1, 1: 3, 3: -2, 5: -2, 9: -2,
             7: 1, 13: 1, 11: 1, 14: -1}
    assert len(terms) == 11
    for d in range(16):
        if d.bit_count() <= 2:
            assert sum(c for a, c in terms.items() if a & d == d) == (2 if d == 0 else 0)
    assert sum(c*c for c in terms.values()) == 28
    return len(terms)


def verify_graphs():
    # Enumerate undirected graphs on up to 4 retained vertices with loops.
    # Vertex weights are 1,2,3,4 times a common unit, so this is a weighted check.
    tested = 0
    for n in range(1, 5):
        points = range(n)
        edges = [(i, j) for i in points for j in points if i <= j]
        for mask in range(1 << len(edges)):
            adj = set()
            for bit, (i, j) in enumerate(edges):
                if mask & (1 << bit):
                    adj.update(((i, j), (j, i)))
            weights = list(range(1, n+1))
            s = sum(weights)
            missing = s*s-sum(weights[i]*weights[j] for i, j in adj)
            triangles = sum(weights[i]*weights[j]*weights[k] for i,j,k in product(points, repeat=3)
                            if (i,j) in adj and (j,k) in adj and (k,i) in adj)
            if 2*missing < s*s:
                assert s*triangles >= (s*s-missing)*(s*s-2*missing)
            tested += 1
    return tested


def verify_constants():
    s = 1-Q(1,8)-Q(1,7)
    e = Q(1,7)
    assert s == Q(41,56)
    lower = (s*s-e)*(s*s-2*e)/s
    assert lower == Q(967905,7200256) and lower-Q(1,8) == Q(67873,7200256)
    assert (1-Q(65,100))**2 < Q(1,8)
    primes = [3,5,7,11,13,17,19,23,29,31]
    loc = prod(1-Q(1,(p-1)**2) for p in primes)*(1-Q(1,60))
    assert loc > Q(65,100)
    assert Q(59,100)*Q(79,100)>Q(46,100)
    assert Q(61,100)*Q(81,100)<Q(50,100)
    assert Q(79,100) / Q(101,100)**2 > Q(61,100)
    assert Q(1,64)*16**2==4 and 16**3==4096
    for x,y,z,u in product([Q(-3,2),Q(-145,100)], [Q(95,100),Q(1)],
                           [Q(95,100),Q(1)], [Q(1,10),Q(15,100)]):
        assert x+y+z >= Q(40,100) and -(x+y+u)>=Q(30,100)
    return lower, loc


if __name__ == "__main__":
    assert __debug__, "Run this verification without -O"
    print("Boolean labels", verify_boolean_relation())
    print("Weighted graphs", verify_graphs())
    print("Triangle lower and local lower bounds", *verify_constants())

