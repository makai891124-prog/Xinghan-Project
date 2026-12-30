#!/usr/bin/env python3
"""Fixed first bits, endpoint switches, and an independent check of the counts.

python tree_layers.py
python tree_layers.py --through 6

Trees have n+1 leaves. The positions are X=0, P=1, S=2..n+1, Y=n+2, Q=n+3.
The colours of the P,Q anchors are binary 10 and 00. X=0i and Y=1j.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations_with_replacement, product

from tree_pair import trees, size, interior


def page(t, vertices):
    """Include the root edge and every child interval."""
    assert len(vertices) == size(t) + 1
    yield vertices[0], vertices[-1]
    if t != 1:
        l, r = t
        yield from page(l, vertices[:size(l) + 1])
        yield from page(r, vertices[size(l):])


def switch(first, graph, upper):
    """Build a separating mark using only the first bits."""
    y = len(first) - 2
    q = y + 1
    prev = {0: None}
    queue = [0]
    for a in queue:
        for b in graph[a]:
            if b not in prev:
                queue.append(b)
                prev[b] = a
    if q not in prev:
        mark = set(prev)
        direction = 'X'
    else:
        # Traverse a dark path. Add signed steps from its upper edges only.
        f = [0] * len(first)
        b = q
        while prev[b] is not None:
            a = prev[b]
            if tuple(sorted((a, b))) in upper:
                for v in range(len(f)):
                    f[v] += (a < v) - (b < v)
            b = a
        assert f[1] == 1 and f[y] == 0
        mark = {v for v, k in enumerate(first) if k == 1 and f[v] == 0}
        direction = 'Y'
    assert 1 not in mark and q not in mark
    assert (0 in mark) != (y in mark)
    assert all((a in mark) == (b in mark) for a, row in enumerate(graph) for b in row)
    return direction, mark


def mass(first, graph):
    """The second bits must alternate along each retained edge."""
    y = len(first) - 2
    anchors = {1, y + 1}
    counts = Counter()
    bit = {}
    options = []
    for v in range(len(first)):
        if v in bit:
            continue
        bit[v] = 0
        part = [v]
        for a in part:
            for b in graph[a]:
                if b not in bit:
                    part.append(b)
                    bit[b] = 1 - bit[a]
                elif bit[b] == bit[a]:
                    return (0, 0, 0, 0)
        fixed = {bit[b] for b in part if b in anchors}
        if len(fixed) > 1:
            return (0, 0, 0, 0)
        if fixed:
            c = next(iter(fixed))
            for a in part:
                bit[a] ^= c
        else:
            options.append(part)
    ends = [p for p in options if 0 in p or y in p]
    for choice in product(range(2), repeat=len(ends)):
        i, j = bit[0], bit[y]
        for toggle, part in zip(choice, ends):
            if 0 in part:
                i ^= toggle
            if y in part:
                j ^= toggle
        counts[2 * i + j] += 2 ** (len(options) - len(ends))
    return tuple(counts[k] for k in range(4))


def run(t, u, verbose=False):
    n = size(t) - 1
    s = list(range(2, n + 2))
    top = set(page(t, [0, *s, n + 2]))
    bottom = set(page(u, [1, *s, n + 3]))
    counts = [0] * 4
    types = Counter()
    for row in product((0, 1), repeat=n):
        first = (0, 1, *row, 1, 0)
        graph = [[] for _ in first]
        for a, b in top | bottom:
            if first[a] == first[b]:
                graph[a].append(b)
                graph[b].append(a)
        step, mark = switch(first, graph, top)
        a, b, c, d = values = mass(first, graph)
        if step == 'X':
            assert (a, b) == (c, d)
        else:
            assert (a, c) == (b, d)
        assert a + d == b + c
        if n:
            assert a * d == b * c == 0
        assert all(w & (w - 1) == 0 for w in values)
        types[step, bool(sum(values))] += 1
        if verbose:
            print(''.join(map(str, row)), step, values, 'toggle', sorted(mark))
        counts = [x + y for x, y in zip(counts, values)]
    ref = [(interior(t, i, j + 2) & interior(u, 2, 0)).bit_count()
           for i, j in product((0, 1), repeat=2)]
    assert counts == ref, (t, u, counts, ref)
    if verbose:
        print('total', counts, 'direct check', ref)
    return types


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--through', type=int, choices=range(2, 8), default=5)
    args = parser.parse_args()
    run((1, (1, ((1, 1), 1))), ((1, (1, 1)), (1, 1)), True)
    for nleaves in range(2, args.through + 1):
        c = Counter()
        for a, b in combinations_with_replacement(trees(nleaves), 2):
            c.update(run(a, b))
        print(nleaves, sum(c.values()), 'first-bit rows', dict(sorted(c.items())))
