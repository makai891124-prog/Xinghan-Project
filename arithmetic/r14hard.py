"""Finite cross-check of r14hard.md; Python standard library only.

Compare packed triangle convolution, sparse degree tests, prefix reachability
and the all-peaks local confluence decision against direct graph enumeration.
The artificial predicates exercise non-empty boundaries. They are not claims
about the prime graph. The code checks identities, not asymptotic complexity.
"""
from random import Random
from math import isqrt
import json

SEED = 0x14967


def test(B, P):
    # P contains odd numbers >= 3. Only indices <= 2B are relevant.
    A = [int(i in P) for i in range(2 * B + 1)]
    M = 1 << (2 * B).bit_length()
    A.extend([0] * (M - len(A)))
    b = [A[2 * B - i] if i <= 2 * B else 0 for i in range(M)]
    m = M.bit_length()

    def pack(p):
        return sum(a << (m * i) for i, a in enumerate(p))

    def digit(v, i):
        return (v >> (m * i)) & ((1 << m) - 1)

    c = pack(A) ** 2
    pa = [0] * (2 * M)

    def add(i, j):
        if j - i == 1:
            pa[i + i] += A[i] * b[i]
            return
        k = (i + j) // 2
        v = pack(A[i:k]) * pack(b[k:j])
        for t in range(j - i - 1):
            pa[i + k + t] += digit(v, t)
        add(i, k)
        add(k, j)

    add(0, M)
    # Full adjacency on the induced prefix, including pins at 1 and 2.
    chi = [set(), {0}, {0}] + [
        {y for y in range(x - 2) if x + y in P and x - y in P}
        for x in range(3, B + 1)
    ]
    U = set()
    inside = {}
    for x in range(3, B + 1):
        d = (digit(c, 2 * x) + A[x]) // 2
        assert d == len(chi[x])
        if d <= len(U):
            sub = {y for y in U if x + y in P and x - y in P}
            if len(sub) == d:
                U.add(x)
                inside[x] = sub
    ent = set()
    for y in range(3, B + 1):
        p = pa[2 * B + 2 * y]
        assert p == sum(y in S for S in chi)
        if y in U and p > sum(y in S for S in inside.values()):
            ent.add(y)

    def grow(S, adj):
        while True:
            n = len(S)
            for x, ch in adj.items():
                if x in S or ch & S:
                    S.update(ch | {x})
            if n == len(S):
                return S

    V = set(range(B + 1)) - U
    assert V | grow(ent.copy(), inside) == grow({0}, dict(enumerate(chi)))

    # T[x] is the full reflexive transitive closure of descent from x.
    T = []
    for x, cs in enumerate(chi):
        T.append({x} | set().union(*(T[y] for y in cs)))
    assert U == {x for x in range(B + 1) if 0 not in T[x]}
    ok = all(T[a] & T[b] for ch in chi for a in ch for b in ch)
    h = {}
    partial = not ent
    for x in inside:
        labels = {h[v] for v in inside[x]}
        if len(labels) > 1:
            partial = False
            break
        h[x] = next(iter(labels)) if labels else x
    assert partial == ok
    return len(U), len(ent), int(not ok)


def run():
    if not __debug__:
        raise RuntimeError("Assertions required")
    R = Random(SEED)
    ps = {n for n in range(3, 259, 2)
          if all(n % d for d in range(3, isqrt(n) + 1, 2))}
    res = []
    for B in range(3, 129):
        for k in range(11):
            P = ps if not k else (
                {p for p in range(3, B * 2 + 1, 2) if R.random() < k / 14} | {3}
            )
            result = test(B, P)
            if not k:
                assert result == (0, 0, 0)
            res.append(result)
    summary = dict(seed=SEED, cases=len(res), prime_prefixes=126,
                   artificial_prefixes=len(res) - 126,
                   nonempty=sum(bool(a) for a, b, c in res),
                   entry=sum(bool(b) for a, b, c in res),
                   conflict=sum(c for a, b, c in res))
    assert (summary["cases"], summary["nonempty"], summary["entry"],
            summary["conflict"]) == (1386, 1009, 788, 822)
    return summary


if __name__ == "__main__":
    print(json.dumps(run()))
