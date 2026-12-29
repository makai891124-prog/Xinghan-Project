"""Same number of genuine switches, different joint feasibility.

The graph is a plantri 5.8 sample. All checks run here from the rotation
system. No generator, package or stored solution file is needed.
"""
from itertools import product

from mesh import read, check, require
from pin_example import MAP, BAD, GOOD, coordinates, evaluate, read_colour

NET = read("bcdef,afghc,abhid,acijke,adklf,aelmgb,bfmnh,bgnoic,chojd,"
           "diopk,djpqle,ekqmf,flqng,gmqpoh,hnpji,jonqk,kpnml")
LEFT, RIGHT = (0, 6, 8, 10), (0, 6, 10, 14)
COLUMNS = [(1, 0, -1, 0), (1, 0, 0, -1), (-1, 1, 0, 0),
           (0, 0, -1, 1), (-1, -1, -1, 0), (-1, 1, -2, -4)]
P = (1, 2, 2, 0, 0, 1)
Q = (1, 1, 2, 0, 1, 2)
R = (1, 2, 1, 1, 0, 2)
SIGNS = (1, -1, -1, -1, -1, 1)


def census(g, pins):
    nodes = check(g)
    require(set(pins) and len(set(pins)) == len(pins))
    require(all(not set(pins).intersection(g[p]) for p in pins))
    seen, queue = {pins[0]}, [pins[0]]
    for x in queue:
        for y in g[x]:
            if y not in seen and (x in pins or y in pins):
                seen.add(y)
                queue.append(y)
    require(len(seen) == len(g), "the fixed sides do not span")
    cols, trees, side = coordinates(g, pins)
    which = {x: i for i, tree in enumerate(trees) for x in tree}
    require(set(which) == set(range(len(nodes))))
    edges = [0] * len(trees)
    for (x, y), u in side.items():
        if x < y and x not in pins and y not in pins:
            v = side[y, x]
            require(which[u] == which[v])
            edges[which[u]] += 1
    require(all(len(t) == e+1 for t, e in zip(trees, edges)))
    weight = sum(len(g[p]) for p in pins)
    require(len(cols) == weight-len(g)+2)
    print(pins, "weight", weight, "trees", list(map(len, trees)),
          "sign choices", 2**len(cols))
    return cols


def zero(cols, signs):
    return all(sum(a*s for a, s in zip(row, signs)) % 3 == 0 for row in zip(*cols))


def squares(v):
    return tuple(x*x % 3 for x in v)


def fourth(sq):
    # A quadratic function of the six squares.
    a, b, c, d, e, f = sq
    return ((b+e-a)*(c-e-f)-(b+f-d)*e) % 3


def main():
    census(MAP, BAD)
    census(MAP, GOOD)
    left, right = census(NET, LEFT), census(NET, RIGHT)
    require(left == COLUMNS and len(right) == 6 and 14 in NET[8])
    require(all(zero(left, v) for v in (P, Q, R)))
    mix = tuple((-a+b+c) % 3 for a, b, c in zip(*map(squares, (P, Q, R))))
    require(mix == (1,)*6 and fourth(mix) != 0)
    print("mixed squares", mix, "fourth degree", fourth(mix))
    # Independent regression on this one small matrix. The general proof
    # of the component count reads none of these data.
    kernel = [s for s in product(range(3), repeat=6) if zero(left, s)]
    require(len(kernel) == 27 and all(fourth(squares(s)) == 0 for s in kernel))
    require(all(0 in s for s in kernel))
    require(zero(right, SIGNS))
    sums, flux = evaluate(NET, RIGHT, SIGNS)
    colours = read_colour(NET, RIGHT, flux)
    require(sums == [3, 3, -6, -3] and colours == "01231303120212013")
    print("shift 8 to 14", SIGNS, sums, colours)


if __name__ == "__main__":
    main()
