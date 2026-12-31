"""Two records on a 14-vertex triangulation. See SPLICE.md.

No external data or dependencies. An ordinary run prints all 30 paths.
The optional --stats pass compares the two tests on 114 by 114 inputs.
"""
from collections import Counter, deque
from itertools import combinations, permutations, product
import sys

from sign_distance import BAD, E, N, NB, colorings, relabel

A, B = BAD
Z = '01013202301312'
W = '13120202013132'


def check_bad(z):
    assert len(z) == N
    assert [e for e in E if z[e[0]] == z[e[1]]] == [BAD]


def force(z, w, root):
    # parent pointers also certify reachability
    seen = {root: None}
    q = deque([root])
    while q:
        i = q.popleft()
        for j in NB[i]:
            if j not in seen and w[i] == z[j]:
                seen[j] = i
                q.append(j)
    return seen


def cycles(z):
    c = z[A]
    for k in range(1, 4):
        for r in permutations(sorted(set('0123') - {c}), k):
            s = (c,) + r
            p = list('0123')
            for v, d in zip(s, s[1:]+s[:1]):
                p[int(v)] = d
            yield ''.join(s), relabel(z, p)


def show_blocked(z):
    check_bad(z)
    rows = list(cycles(z))
    assert len({k for k, _ in rows}) == 15
    print('record', z)
    for k, w in rows:
        seen = force(z, w, A)
        assert B in seen
        path = [B]
        while path[-1] != A:
            path.append(seen[path[-1]])
        path.reverse()
        assert all(j in NB[i] and w[i] == z[j] for i, j in zip(path, path[1:]))
        assert (len(path)-1) % len(k) == 0
        print(k, path)


def splice(z, w, start, end):
    seen = force(z, w, start)
    if end in seen:
        return None
    s = ''.join(w[i] if i in seen else z[i] for i in range(N))
    assert all(s[i] != s[j] for i, j in E)
    return s, sorted(seen)


def transversal(z, w):
    # Only the submatrix away from the marked row and column matters.
    rows = sorted(set('0123') - {z[A]})
    cols = sorted(set('0123') - {w[A]})
    cells = set(zip(z, w))
    for p in permutations(cols):
        picks = list(zip(rows, p))
        if all(cell in cells for cell in picks):
            return picks
    return None


def cover(z, w):
    rows = sorted(set('0123') - {z[A]})
    cols = sorted(set('0123') - {w[A]})
    for k in range(3):
        for p in combinations(rows, k):
            for q in combinations(cols, 2-k):
                left = z[A]+''.join(p)
                right = w[A]+''.join(q)

                def label(i):
                    if i != B and z[i] in left:
                        return str(left.index(z[i]))
                    if w[i] in right:
                        return str(len(left)+right.index(w[i]))
                    return 'x'

                l = ''.join(label(i) for i in range(N))
                if 'x' not in l:
                    assert all(l[i] != l[j] for i, j in E)
                    return left, right, l
    return None


def check():
    show_blocked(Z)
    show_blocked(W)
    assert len(E) == 36 and N == 14
    assert transversal(Z, W) == [('1', '3'), ('2', '2'), ('3', '0')]
    assert cover(Z, W) is None
    out = splice(Z, W, A, B)
    assert out == ('13023202301312', [0, 1, 3])
    print('combined', out)
    assert [Z[i] for i in (1, 3)] == ['1', '1'] and W[1] != W[3]
    diff = [i for i in range(N) if Z[i] != W[i]]
    good = set()
    for mask in range(1 << len(diff)):
        selected = {i for j, i in enumerate(diff) if (mask >> j) & 1}
        s = ''.join(W[i] if i in selected else Z[i] for i in range(N))
        if all(s[i] != s[j] for i, j in E):
            good.add(s)
    assert out[0] in good
    print('all proper choices among', 1 << len(diff), 'options:', len(good))


def stats():
    labels = list(colorings(BAD))
    assert len(set(labels)) == len(labels) == 114
    for z in labels:
        check_bad(z)
    hard = {z for z in labels if all(B in force(z, t, A) for _, t in cycles(z))}
    assert len(hard) == 18
    total, restricted = Counter(), Counter()
    for z, w in product(labels, repeat=2):
        # Keep one fixed relative naming. The two tests do not see the
        # same data. A row/column cover may freely rename the four classes.
        t = relabel(w, '1023')
        a = cover(z, t) is not None
        assert a == (transversal(z, t) is None)
        b = (splice(z, t, A, B) or splice(z, t, B, A)) is not None
        total[a, b] += 1
        if z in hard and w in hard:
            restricted[a, b] += 1
    print('ordered pairs by (cover, splice)', total)
    print('both block 15 cycles', restricted)
    assert total == {(False, False): 7420, (False, True): 4496,
                     (True, False): 556, (True, True): 524}
    assert restricted == {(False, False): 288, (False, True): 36}


if __name__ == '__main__':
    check()
    if '--stats' in sys.argv:
        stats()
