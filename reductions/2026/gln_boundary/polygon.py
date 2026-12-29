"""Colour walk and its exact signed-height dual on a polygon."""
from __future__ import annotations
import argparse
import json

from seam import COLOURS, charge, first, power, require, times, transform, words, digits
from strips import Diagram, cap, evaluate, seal, sphere


def starts(x):
    """True start colours on the rim, with all intermediate labels nonzero."""
    s, excluded = 0, {0}
    for a in x:
        s ^= a
        excluded.add(s)
    return tuple(a for a in COLOURS if a not in excluded) if not s else ()


def pentagon(x):
    require(len(x) == 5, 'five ports')
    a, b, c, d, _ = x
    return int(not charge(x) and ((a == b) ^ (c == d) ^ (a == d)))


def closed_heights(d):
    """Read a matrix product from right to left. Heights -1,0,+1 are integers."""
    valid = []
    for start in (-1, 0, 1):
        h = start
        path = [h]
        for dot in reversed(d):
            v = h + dot - 1
            if not -1 <= v <= 1 or v == h == 0:
                break
            path.append(v)
            h = v
        else:
            if start == h:
                valid.append(tuple(path))
    return valid


def circle(k):
    require(k >= 3, 'polygon length')
    return Diagram([((j-1) % k, j, k+j) for j in range(k)], tuple(range(k, 2*k)), (0,)*(2*k))


def witness(k):
    return (0, 2) + (1,)*(k-2)


def spectrum(k):
    f = [power(times(*x), 2) if len(starts(x)) % 2 else 0 for x in words(k)]
    result = transform(f, k)
    support = 0
    for d, a in zip(digits(k), result):
        require(a == len(closed_heights(d)) % 2, ('height trace', d))
        if a:
            require(sum(d) == k, ('non-middle layer', d))
            support += 1
    require(support and first(f, k)[0] == k, 'missing witness')
    return support


def demo(k):
    require(3 <= k <= 10, 'choose 3..10')
    g = seal(circle(k), cap((2,)*k), witness(k))
    stars = g.stars[:k]+g.stars[k:][::-1]
    value, peak = evaluate(Diagram(stars, (), g.dots))
    require(value == {(): 1}, 'direct calculation on a closed net')
    return dict(sphere(g), k=k, seam=witness(k), internal_dots=sum(g.dots)-k,
                reading=value[()], signed_heights=closed_heights(witness(k)),
                peak=peak, nonzero_tests=spectrum(k))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description='Closed height trace for a genuine face')
    parser.add_argument('k', type=int, default=5, nargs='?')
    print(json.dumps(demo(parser.parse_args().k), indent=2))
