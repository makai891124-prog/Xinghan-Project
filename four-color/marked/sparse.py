"""Leaf elimination and one-coefficient checks for a planar cup-and-zip certificate.

A seed in at most two factors can take all its incident factors at once.
Those choices are forced in that coefficient. Its deletion is lossless for
nonvanishing in the cube-zero ring. Only the remaining core needs expansion.
"""
from __future__ import annotations
from collections import Counter
from functools import lru_cache
from operator import xor
from functools import reduce
from foam import check, forms, indices, truncated, reductions


def trim(n, fs):
    quota = [0]*n
    current = list(fs)
    left = set(range(n))
    while left:
        counts = Counter(i for f in current for i in indices(f))
        options = [(counts[i], i) for i in left if counts[i] <= 2]
        if not options:
            break
        # Prefer to use the largest possible number of ones on the disks.
        _, i = min(options, key=lambda r: (r[0] != 1, -r[0], r[1]))
        quota[i] = counts[i]
        left.remove(i)
        current = [m for m in current if not (m >> i & 1)]
    return quota, current, sorted(left)


def small(fs, n, term_limit=150000):
    """None = zero, OverflowError = budget exhausted."""
    if any(f == 0 for f in fs) or len(fs) > 2*n:
        return None
    q, core, left = trim(n, fs)
    if len(core) > 2*len(left):
        return None
    terms = {0}
    for f in sorted(core, key=lambda m:(m.bit_count(), m)):
        updated = set()
        for x in terms:
            for i in indices(f):
                if (x >> (2*i)) & 3 == 2:
                    continue
                t = x + (1 << (2*i))
                if t in updated:
                    updated.remove(t)
                else:
                    updated.add(t)
            if len(updated) > term_limit:
                raise OverflowError('core expansion')
        terms = updated
        if not terms:
            return None
    def key(t):
        return (sum(((t >> (i*2)) & 3) == 0 for i in left), t)
    x = min(terms, key=key)
    for i in left:
        q[i] = (x >> (i*2)) & 3
    return tuple(2-e for e in q)


def target_bit(fs, target):
    """Direct coefficient recurrence, independent of trim and product traversal."""
    @lru_cache(None)
    def solve(factors, q):
        if not factors:
            return int(not any(q))
        live = sum(1 << i for i, e in enumerate(q) if e)
        # a factor has to contribute to one still available variable
        m = min(factors, key=lambda x: (live & x).bit_count())
        k = factors.index(m)
        r = factors[:k]+factors[k+1:]
        y = 0
        for i in indices(m & live):
            y ^= solve(r, q[:i]+(q[i]-1,)+q[i+1:])
        return y
    return solve(tuple(fs), tuple(target))


def audit(vs, cert):
    base = vs
    for step in cert.steps:
        options = dict(reductions(vs))
        check(step in options, 'incorrect move')
        vs = options[step]
    check(not vs, 'missing steps')
    caps, fs, lab = forms(cert.steps)
    check(len(caps) == len(cert.dots), 'wrong number of caps')
    check(all(type(x) is int and x in (0, 1, 2) for x in cert.dots), 'invalid marks')
    check(set(lab) == {e for v in base for e in v}, 'edge names')
    check(all(reduce(xor, (lab[e] for e in t)) == 0 for t in base), 'boundary')
    check(len(fs)+sum(cert.dots) == 2*len(caps), 'degree')
    check(target_bit(fs, tuple(2-i for i in cert.dots)) == 1, 'target vanishes')
    return dict(zips=len(fs), seeds=len(caps), mass=sum(cert.dots),
                core=len(trim(len(caps), fs)[2]), evaluation=1)


def test():
    import random
    from foam import DODECA, find
    rng = random.Random(90913)
    for n in range(1, 7):
        for _ in range(120):
            fs = [rng.randrange(1, 1 << n) for _ in range(rng.randint(0, 2*n+1))]
            terms = truncated(fs)
            d = small(fs, n)
            check((d is not None) == bool(terms), 'wrong decision')
            if d is not None:
                x = sum((2-a) << (2*i) for i, a in enumerate(d))
                check(x in terms, 'invalid monomial')
                check(target_bit(fs, [2-a for a in d]) == 1, 'coefficient mismatch')
    cert, _ = find(DODECA)
    print('PASS 720 small products and dodecahedron', audit(DODECA, cert))


if __name__ == '__main__':
    test()
