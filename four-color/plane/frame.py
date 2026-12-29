"""Construct one full readout from three partial records and a collision.

No graph-colouring search, no stored frame used as a full solution. An
independent comparison uses the 17-face obstruction from six.py.
"""
from itertools import product
from mesh import read, require
from pin_example import coordinates, evaluate, read_colour
from six import NET, LEFT, P, Q, R, zero, census

GRAPH = read("bcdef,afghc,abhid,acije,adjkf,aeklgb,bflmh,bgmic,chmnjd,"
             "dinke,ejnlf,fknmg,glnih,imlkj")
PINS = (0, 6, 8, 10)
FRAME = ((1, 0, 2, 0, 0, 1, 0, 2, 2),
         (2, 1, 2, 0, 0, 1, 0, 1, 2),
         (2, 0, 1, 1, 2, 1, 2, 2, 1))
CORNERS = ((1, 1), (1, 2), (2, 1), (2, 2))


def diff(s, t):
    return tuple((a-b) % 3 for a, b in zip(s, t))


def types(frame):
    out = []
    for p, q, r in zip(*frame):
        require((-p*p+q*q+r*r) % 3 == 1)
        if p:
            out.append(CORNERS.index((p*q % 3, p*r % 3)))
        else:
            out.append(4 if q else 5)
    return out


def offset(frame, tag, cost):
    return tuple(p*cost[j] % 3 if j < 3 else 0 for p, j in zip(frame[0], tag))


def response(cols, v):
    return tuple(sum(a*b for a, b in zip(v, row)) % 3 for row in zip(*cols))


def bills(cols, frame):
    require(all(len(v) == len(cols) and zero(cols, v) for v in frame))
    tag = types(frame)
    require(set(tag) == set(range(6)))
    seen = {}
    # Only 3 coefficients, independent of the number of switches.
    for cost in product(range(3), repeat=3):
        due = response(cols, offset(frame, tag, cost))
        if due in seen:
            return diff(seen[due], cost), (seen[due], cost, due)
        seen[due] = cost
    return None, len(seen)


def square(a, b, c, d):
    """Collapse two forbidden values on a row that is not constant."""
    if a == b:
        if c != d:
            x, y, z = square(c, d, a, b)
            return x, -y % 3, z
        require(a != c)
        x, y, z = square(a, c, b, d)
        return x, z, y
    z = (a-b) % 3
    v = next(t for t in range(3) if (t+z+c) % 3 and (t-z+d) % 3)
    u = next(t for t in range(3) if t != v and (t+z+a) % 3)
    x, y = -(u+v) % 3, (v-u) % 3
    require(y*z and (x+y) % 3 == u and (x-y) % 3 == v)
    return x, y, z


def main():
    cols = census(GRAPH, PINS)
    cost, witness = bills(cols, FRAME)
    require(cost is not None)
    print("collision", witness)
    w = offset(FRAME, types(FRAME), cost)
    require(zero(cols, w))
    x, y, z = square(*cost, 0)
    v = [(x*p+y*q+z*r+t) % 3 for (p, q, r), t in zip(zip(*FRAME), w)]
    require(all(v) and zero(cols, v))
    signs = [1 if u == 1 else -1 for u in v]
    sums, flux = evaluate(GRAPH, PINS, signs)
    print("normal offsets", cost, "axis and corner choices", (x, y, z))
    print("readout", w, signs, sums, read_colour(GRAPH, PINS, flux))
    cost, count = bills(coordinates(NET, LEFT)[0], (P, Q, R))
    require(cost is None and count == 27)
    print("17 faces, distinct responses", count)


if __name__ == "__main__":
    main()
