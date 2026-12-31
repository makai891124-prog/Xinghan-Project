"""A single-error assignment can require more than one pair exchange.
Run python -B sign_distance.py. Uses only the standard library. All vertices
and oriented triangular faces are numbered from zero. See PAIR-TEST.md.
"""
from collections import Counter
import sys
from itertools import combinations, permutations

ROWS = ('bcdef,afghc,abhid,acije,adjkf,aeklgb,bflmh,bgmic,chmnjd,'
        'dinke,ejnlf,fknmg,glnih,imlkj')
Z = '12123010312320'
BAD = (0, 2)
SECOND = __name__ == '__main__' and '--second' in sys.argv
if SECOND:
    ROWS = ('bcdefg,aghc,abhd,achijke,adklf,aelmig,afihb,bgidc,'
            'dhgfmj,dimnk,djnle,eknmf,flnji,jmlk')
    BAD = (0, 3)
    Z = '01301232132301'

SIDE = __name__ == '__main__' and '--side' in sys.argv
if SIDE:
    ROWS = ('bcdefgh,ahijklc,ablmd,acmne,adnof,aeopg,afpqh,agqib,'
            'bhqrj,birsk,bjstl,bktmc,cltund,dmuvoe,envpf,fovwrqg,'
            'gprih,iqpwxsj,jrxtk,ksxuml,mtxwvn,nuwpo,pvuxr,rwuts')
    BAD = (12, 20)
NB = [[ord(c)-97 for c in s] for s in ROWS.split(',')]
N = len(NB)
D = {(i, j) for i in range(N) for j in NB[i]}
E = sorted((a, b) for a, b in D if a < b)


def faces():
    assert len(E) == 3*N-6 and len(D) == 2*len(E)
    assert all((j, i) in D and j > 0 and j < N for i, j in E)
    assert sum(map(len, NB)) == len(D) and all((b, a) in D for a, b in D)
    seen = {0}
    for _ in NB:
        seen |= {j for a in seen for j in NB[a]}
    assert len(seen) == N
    result, used = [], set()
    for a, b in sorted(D):
        if (a, b) in used:
            continue
        i, j = a, b
        triangle = []
        while (i, j) not in used:
            used.add((i, j))
            triangle.append(i)
            i, j = j, NB[j][(NB[j].index(i)+1) % len(NB[j])]
        assert (i, j) == (a, b) and len(triangle) == len(set(triangle)) == 3
        result.append(tuple(triangle))
    assert used == D and N-len(E)+len(result) == 2
    return result


F = faces()


def signs(c, faulty):
    # Positive if the three clockwise label differences have centered sum +2.
    spins, holes = set(), []
    for t, (a, b, d) in enumerate(F):
        x, y, z = int(c[a]), int(c[b]), int(c[d])
        if len({x, y, z}) != 3:
            holes.append(t)
            continue
        load = (y-x) % 4 + (z-y) % 4 + (x-z) % 4 - 6
        assert abs(load) == 2
        if load > 0:
            spins.add(t)
    if not faulty:
        assert not holes and 2*len(spins) == len(F)
        return [frozenset(spins)]
    assert len(holes) == 2 and 2*(len(spins)+1) == len(F)
    return [frozenset(spins | {h}) for h in holes]


def colorings(skip=None, partial='0'):
    # Every assignment has a unique translate mod 4 whose first entry is 0.
    i = len(partial)
    if i == N:
        yield partial
    else:
        forbidden = {partial[j] for j in NB[i] if j < i and (j, i) != skip}
        for v in '0123':
            if v in forbidden or (skip and i == skip[1] and v != partial[skip[0]]):
                continue
            yield from colorings(skip, partial+v)


def relabel(c, p):
    return ''.join(p[int(i)] for i in c)


def dual():
    near = {}
    for i, (a, b, c) in enumerate(F):
        for e in ((a,b), (b,c), (c,a)):
            assert e not in near
            near[e] = i
    assert near.keys() == D
    return [(near[a,b], near[b,a]) for a, b in E]


DUAL = dual()


def worst_cut(spins):
    # Integer residual search, independent of the proper-label list.
    n = len(F)
    assert 2*len(spins) == n
    source, sink = n, n+1
    cap = [dict() for _ in range(n+2)]
    for i, j in DUAL:
        cap[i][j] = cap[i].get(j, 0) + 1
        cap[j][i] = cap[j].get(i, 0) + 1
    for i in range(n):
        a, b = (source, i) if i in spins else (i, sink)
        cap[a][b] = 2
        cap[b][a] = 0
    total = 0
    while True:
        q, prev = [source], {source: None}
        for a in q:
            for b in cap[a]:
                if cap[a][b] > 0 and b not in prev:
                    prev[b] = a
                    q.append(b)
        if sink not in prev:
            break
        total += 1
        v = sink
        while v != source:
            u = prev[v]
            cap[u][v] -= 1
            cap[v][u] += 1
            v = u
    U = set(q) - {source}
    excess = 2*(len(spins & U) - len(U - spins))
    border = sum((a in U) != (b in U) for a,b in DUAL)
    assert excess - border == n - total
    return excess - border, U


def audit(spins):
    gap, cut = worst_cut(spins)
    assert gap == 1
    for i in spins:
        for j in set(range(len(F))) - spins:
            test = (spins - {i}) | {j}
            problem, region = worst_cut(test)
            assert problem > 0
            # A concrete violated inequality certifies failure on its own.
            assert 2*(len(test & region) - len(region - test)) > sum(
                (a in region) != (b in region) for a,b in DUAL)
    return cut


def check():
    assert [e for e in E if Z[e[0]] == Z[e[1]]] == [BAD]
    valid = {}
    direct = 0
    for c in colorings():
        direct += 4
        valid[signs(c, False)[0]] = c
    print('legal labels', direct, 'distinct signs', len(valid))
    if not SECOND:
        assert direct == 480 and len(valid) == 108
    changes, checked = [], set()
    witness = None
    for p in permutations('0123'):
        for a in signs(relabel(Z, p), True):
            d = min(len(a - v) for v in valid)
            changes.append(d)
            if a not in checked:
                audit(a)
                checked.add(a)
            if witness is None or witness[0] > d:
                v = next(v for v in valid if len(a-v) == d)
                witness = d, ''.join(p), sorted(a), sorted(a-v), sorted(v-a), valid[v]
    print('all 24 orders and both directions', sorted(Counter(changes).items()))
    print('distinct starting signs', len(checked), 'checks per start', 1+len(F)**2//4)
    print('smallest distance, order, positives, losses, gains, legal label', witness)
    by_record = Counter()
    closest = None
    for c in colorings(BAD):
        vals = []
        for index, a in enumerate(signs(c, True)):
            if SECOND and a not in checked:
                audit(a)
                checked.add(a)
            vals.append(min(len(a-v) for v in valid))
            if a in valid and closest is None:
                closest = c, index, valid[a], sorted(a)
        by_record[min(vals)] += 1
    print('same edge, best direction per fixed label mod translations', sorted(by_record.items()))
    print('same edge, direct example', closest)
    if not SECOND:
        assert changes == [2] * 48
        assert closest is not None and by_record == {0:40, 1:28, 2:46}
        assert worst_cut(set(closest[-1]))[0] == 0
    else:
        assert (direct, len(valid)) == (624,88) and Counter(changes) == {2:40, 3:8}
        print('all starts checked on this edge', len(checked))
        assert closest is None and by_record == {2:12}
    assert worst_cut(signs(witness[-1], False)[0])[0] == 0


def check_side():
    # Direct connectivity checks use the original graph. They do not enter
    # the universal Lean argument.
    a, b = BAD
    corners = {a, b} | (set(NB[a]) & set(NB[b]))
    assert corners == {12, 13, 19, 20}
    assert all(len(NB[u]) == 6 for u in corners)
    for size in range(5):
        for removed in combinations(range(N), size):
            rest = set(range(N)) - set(removed)
            stack = [rest.pop()]
            while stack:
                for j in NB[stack.pop()]:
                    if j in rest:
                        stack.append(j)
                        rest.remove(j)
            assert not rest
    assert min(map(len, NB)) == 5
    rows = [s for c in colorings(BAD) for s in signs(c, True)]
    gaps = Counter(worst_cut(s)[0] for s in rows)
    assert len(rows) == len(set(rows)) == 2688 and gaps == {1:2688}
    valid = '012121230303030312121203'
    assert len(valid) == N and all(valid[i] != valid[j] for i,j in E)
    print('edge', BAD, 'four degree-six vertices', sorted(corners))
    print('5-connected. Initial labels modulo translations', len(rows)//2)
    print('signed gap histogram', gaps, 'proper label', valid)


if __name__ == '__main__':
    if SIDE:
        check_side()
    else:
        check()
