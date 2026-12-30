"""Small boundary witnesses labelling abstract rows, not an embedded graph.

No optimiser, solver, downloaded input, or numerical tolerance is needed.
Run python -B probe_six.py from this directory.
"""
from collections import Counter
from itertools import permutations, product


ROWS = """010102 010123 010212 010213 012012 012013 012013 012021 012023
012031 012101 012102 012103 012103 012123 012301 012303 012313"""
ORBITS = """111122 521430
111133 321045
111313 104325
112332 521340
113223 432105
113232 532140
121211 103254
123132 102543
123312 102354
131223 413205
131311 514320
131333 210345
132123 210435
132132 210543
133111 312054
133133 312045
133133 312045
133313 412305
311131 053241
311311 021354
311311 054321
311333 021345
312123 021435
312312 021354
313111 052431
313133 032145
331212 013254
333131 012543
333311 012354"""

def digits(s):
    return tuple(map(int, s))


def normalize(t):
    groups = {}
    return tuple(groups.setdefault(c, len(groups)) for c in t)


def proper(t):
    return len(t) >= 2 and all(x != t[i-1] for i, x in enumerate(t))


def rotate(t, i):
    return t[i:] + t[:i]


def swap(t, i):
    return [t[:i] + (d,) + t[i+1:]
            for d in range(4) if d not in (t[i-1], t[i], t[(i+1) % len(t)])]


def shorten(t, i, k):
    # Delete the middle of (a,b,c) if a != c, or delete b
    # and merge the coincident neighbours if a == c.
    r = rotate(t, i)
    if (r[-1] == r[1]) != (k == 2):
        return None
    return r[k:]


def tests(f):
    """Every sequence of simple tests may stop with a hub at ANY stage."""
    n = len(next(iter(f)))
    assert all(len(t) == n and proper(t) for t in f)
    assert any(len(set(t)) < 4 for t in f)
    count = 1
    if n > 3:
        for i in range(n):
            for k in (1, 2):
                g = {v for t in f if (v := shorten(t, i, k)) is not None}
                assert g
                count += tests(g)
    return count


def orbit(word, involution):
    w = digits(word)
    p = digits(involution)
    assert len(p) == len(w) == 6
    assert all(0 <= j < 6 and p[j] == i and (i == j) == (w[i] == 3)
               for i, j in enumerate(p))
    pairs = [(i, j) for i, j in enumerate(p) if i < j]
    assert all(not (a < c < b < d) for a, b in pairs for c, d in pairs)
    for flips in product((0, 3), repeat=len(pairs)):
        v = list(w)
        for (a, b), mask in zip(pairs, flips):
            v[a] ^= mask
            v[b] ^= mask
        yield tuple(v)


def labels(t):
    return tuple(t[i] ^ t[(i+1) % 6] for i in range(6))


def check():
    rows = [digits(t) for t in ROWS.split()]
    assert len(set(rows)) == 16 and len(rows) == 18
    assert all(t == normalize(t) and proper(t) for t in rows)
    print('Simple sequences including early hub stops:', tests(set(rows)))
    changed = {g for t in rows for g in swap(t, 0)}
    reduced = {v for g in changed if (v := shorten(g, 1, 1)) is not None}
    assert reduced and all(proper(v) and set(v) == set(range(4)) for v in reduced)
    assert len(set(map(normalize, reduced))) == 5
    print('After replacing position 0 and deleting position 1:',
          len(set(map(normalize, reduced))), 'patterns, all blocked')
    expected = Counter()
    for t in rows:
        for perm in permutations(range(4)):
            expected[labels(tuple(perm[x] for x in t))] += 1
    # Four globally translated face rows give the same edge labels.
    cert = Counter()
    for line in ORBITS.splitlines():
        cert.update(orbit(*line.split()))
    for a, b, c in ((1, 2, 3), (2, 3, 1), (3, 1, 2)):
        change = (0, a, b, c)
        renamed = Counter({tuple(change[x] for x in w): 4*z for w, z in cert.items()})
        assert renamed == expected
    print('Noninterlacing pair-flip decompositions verified for all three axes.',
          'Edge words with multiplicities:', sum(cert.values()))


if __name__ == '__main__':
    check()
