"""Reproduce a three-crossing obstruction and palette splits.

Run python -B weave.py with Python 3.10 or later. Pure standard library.
This checks one example independently of the Lean proofs.
"""
from collections import deque
from itertools import combinations

from grid_check import PALETTE, edges, sphere

ROWS = ('bcdef,afghijc,abjkd,ackle,adlmf,aemngb,bfnoh,bgopi,bhpqrsj,'
        'biskc,cjsld,dksrtume,elunf,fmuvog,gnvph,hovqi,ipvtr,iqtls,'
        'irlkj,lrqvu,ltvnm,nutqpo')
Z = '1023032101012102132203'
T = '1323202131013102102203'
X, Y = 1, 8
H = sphere(ROWS)
N = len(H)
V = set(range(N))
GROUPS = ({19, 20}, {2, 10, 18}, {6, 14, 15})
PAY = set.union(*GROUPS)


def fill(graph, active, palette, seed):
    """Enumerate completions of a locally checked seed by smallest list."""
    colour = [''] * len(graph)
    for i, value in seed.items():
        colour[i] = value

    def go(todo):
        if not todo:
            yield tuple(colour)
            return
        best = len(palette) + 1
        for i in sorted(todo):
            choices = palette - {colour[j] for j in graph[i]}
            if not choices:
                return
            if len(choices) < best:
                best, at, options = len(choices), i, choices
        for value in sorted(options):
            colour[at] = value
            yield from go(todo - {at})
            colour[at] = ''

    yield from go(active - set(seed))


def near():
    """Only X-Y is allowed to fail. Try every pair of records."""
    def records(c):
        return [''.join(row) for row in
                fill(H, V, set(PALETTE), {X: c, Y: c})]

    def code(row):
        return sum(1 << (4*i + int(v)) for i, v in enumerate(row))

    assert Y in H[X] and Z[X] == Z[Y] != T[X] == T[Y]
    a, b = records(Z[X]), records(T[X])
    assert Z in a and T in b and len(a) == len(b) == 528
    ids = [code(z) for z in a], [code(t) for t in b]
    best = max((i & j).bit_count() for i in ids[0] for j in ids[1])
    assert best == sum(i == j for i, j in zip(Z, T)) == 16
    assert {i for i in V if Z[i] != T[i]} == {1, 4, 5, 8, 12, 17}
    print('Checked', len(a)*len(b), 'pairs. Minimum changes:', N-best)


def active_edges(c):
    return {(i, j) for i, j in edges(H) if {c[i], c[j]} == {'0', '2'}}


def regions(c):
    todo = {i for i in V if c[i] in '02'}
    result = []
    while todo:
        region = {min(todo)}
        for _ in V:
            region |= {k for i in region for k in H[i] & todo if c[i] != c[k]}
        result.append(region)
        todo -= region
    return result


def crossing(gates):
    """Minimum number of synchronizations between two copies of site 4.
    Travel along a real edge costs zero. Changing sheets costs one.
    Both marks avoid a direct transition under the transposition 0 <-> 2.
    The extra horizontal ties are unnecessary for these particular records.
    """
    graph = [[] for _ in range(2*N)]
    for d, c in ((0, Z), (N, T)):
        for i, j in sorted(active_edges(c)):
            graph[i+d].append((j+d, 0))
            graph[j+d].append((i+d, 0))
    for i in gates:
        graph[i].append((i+N, 1))
        graph[i+N].append((i, 1))
    todo = deque([4])
    dist = {4: 0}
    while todo:
        i = todo.popleft()
        for j, w in graph[i]:
            if dist.get(j, 2*N+1) > dist[i]+w:
                dist[j] = dist[i]+w
                (todo.append if w else todo.appendleft)(j)
    return dist.get(N+4)


def gate_test():
    assert PAY == {i for i in V if Z[i] == T[i] and Z[i] in '02'}
    assert {i for i in V if {Z[i], T[i]} == {'0', '2'}} == {4}
    left = regions(Z)
    right = regions(T)
    assert len(left) == len(right) == 2
    assert {X, Y} <= left[0] and 4 in left[1] and 4 in right[1]
    assert T[X] == T[Y] == '3'
    assert (left[1] & right[0], left[0] & right[0], left[0] & right[1]) == GROUPS
    assert left[1] & right[1] == {4} and 4 not in PAY
    route = [(Z, [4, 12, 20, 19]), (T, [19, 17, 18]),
             (Z, [18, 8, 15, 14, 6]), (T, [6, 5, 4])]
    for colour, path in route:
        assert all(tuple(sorted(pair)) in active_edges(colour)
                   for pair in zip(path, path[1:]))
    assert [path[-1] for _, path in route] == [19, 18, 6, 4]
    assert sum(len(path)-1 for _, path in route) == 11
    total = 0
    for r in range(len(PAY)+1):
        for choice in combinations(sorted(PAY), r):
            d = crossing(set(choice))
            open_all = all(set(choice) & group for group in GROUPS)
            assert d == (3 if open_all else None)
            total += d == 3
    assert total == 3*7*7
    print('8 gates. Of 256 selections,', total, 'work. Each needs 3 crossings.')

def permits(palette, split):
    """Duplicate the specified vertices. Each panel keeps its own edges."""
    extra = {i: N+j for j, i in enumerate(sorted(split))}
    graph = [set() for _ in range(N+len(split))]
    active = {i for i in V if Z[i] in palette or T[i] in palette}
    for c, mapping in [(Z, {}), (T, extra)]:
        for i, j in edges(H):
            if c[i] in palette and c[j] in palette and c[i] != c[j]:
                a, b = mapping.get(i, i), mapping.get(j, j)
                graph[a].add(b)
                graph[b].add(a)
    active |= set(extra.values())
    return next(fill(graph, active, palette, {}), None) is not None


def splits():
    for colours in ('02', '23', '012', '123'):
        I = set(colours)
        joint = {i for i in V if Z[i] in I and T[i] in I}
        d = {i for i in joint if Z[i] != T[i]}
        assert not permits(I, set()) and len(d) == 1
        options = {i for i in joint if permits(I, {i})}
        assert options == ({4} if '0' in I else {6, 12})
        for i in sorted(options):
            a = {j for j in H[i] if Z[j] in I and T[j] not in I}
            b = {j for j in H[i] if Z[j] not in I and T[j] in I}
            assert a and b and a.isdisjoint(b)
            print('Palette', colours, 'single split', i,
                  'exclusive neighbours', sorted(a), sorted(b))


def same_distance():
    """Both examples move the single split to vertex 6."""
    for a, b, solved in [
        ('1023023101013102132203', T, False),
        ('1032032101012102132203', '1232303131012102102203', True)
    ]:
        for initial, refill in [(Z, a), (T, b)]:
            assert len(refill) == N
            assert all(r == c or {r, c} == {'2', '3'}
                       for r, c in zip(initial, refill))
        assert {(i, j) for i, j in edges(H) if a[i] == a[j]} == {(X, Y)}
        assert {(i, j) for i, j in edges(H) if b[i] == b[j]} == (
            set() if solved else {(X, Y)})
        assert {i for i in V if a[i] != b[i]} == {1, 4, 5, 6, 8, 17}
        for colours in ('23', '123'):
            assert {i for i in V if a[i] in colours and b[i] in colours
                    and a[i] != b[i]} == {6}
    print('Same difference set. One second record is legal and one is not.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use Python without -O.')
    near()
    gate_test()
    splits()
    same_distance()
