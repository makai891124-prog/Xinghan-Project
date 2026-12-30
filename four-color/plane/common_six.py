"""Check the six-position identity with integers and rational arithmetic.

This is an independent illustration. The Lean route neither imports these
numbers nor depends on the output. Run python -B common_six.py.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from probe_six import ROWS, normalize, proper

PROJECTIONS = """000101 2345
001001 1245
001010 2345
001011 1235
001101 1345
010001 0145
010010 1345
010011 0135
010100 1235
010101 0123
010110 1245
010111 0125
011001 0245
011010 2345
011011 0235
011101 0345"""


def shared(t):
    return len(set(t[5:] + t[:3]) & set(t[2:]))


def fillable(t):
    left = set(range(4)) - set(t[5:] + t[:3])
    right = set(range(4)) - set(t[2:])
    return any(x != y for x in left for y in right)


def system(closed):
    for line in PROJECTIONS.splitlines():
        mask, places = line.split()
        p = tuple(map(int, mask))
        i, j, k, l = map(int, places)
        assert i < j < k < l and p[i] == p[k] != p[l] == p[j]
        eq = Counter()
        width = 0
        for q in product(range(2), repeat=6):
            if q[i] or q[j]:
                continue
            row = tuple(2 * a + b for a, b in zip(p, q))
            if not proper(row):
                continue
            width += 1
            eq[normalize(row)] += (-1) ** (q[k] + q[l])
        assert width == (16 if mask == '010101' else 4)
        yield [eq[t] for t in closed]


def rank(rows):
    columns = {}
    for row in rows:
        r = list(map(Fraction, row))
        for j in sorted(columns):
            if r[j]:
                r = [a - r[j]*b for a, b in zip(r, columns[j])]
        if any(r):
            pivot = next(i for i, a in enumerate(r) if a)
            columns[pivot] = [a/r[pivot] for a in r]
    return len(columns)


def check():
    words = [t for t in product(range(4), repeat=6) if proper(t)]
    labelled = sorted({normalize(t) for t in words})
    closed = [t for t in labelled if not fillable(t)]
    rows = list(system(closed))
    assert len(words) == 732 and len(labelled) == 31
    assert len(closed) == 18 and len(rows) == rank(rows) == 16
    # The extra geometric obstruction is proved by Patch.partner and
    # Patch.eliminate. It cannot be inferred from the signed equations alone.
    rows.append([int(t == (0, 1, 0, 2, 3, 1)) for t in closed])
    assert rank(rows) == len(closed) - 1
    weights = Counter(tuple(map(int, s)) for s in ROWS.split())
    assert all(sum(x*weights[t] for x, t in zip(eq, closed)) == 0 for eq in rows)
    assert all(weights[normalize(t)] == shared(t) - 2 for t in words)
    assert all(shared(t) <= 2 for t in words if fillable(t))
    counts = Counter(shared(t) for t in words)
    assert sum((k-2)*n for k, n in counts.items()) == 432
    print('proper rows', len(words), 'up to renaming', len(labelled))
    print('signed rank', rank(rows[:-1]), 'with isolation', rank(rows))
    print('common colours | labelled rows | copies per row')
    for x, n in sorted(counts.items()):
        print(f'{x:14d} | {n:13d} | {x-2:14d}')


if __name__ == '__main__':
    check()
