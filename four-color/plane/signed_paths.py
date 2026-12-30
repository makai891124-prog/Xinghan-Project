"""Replay the signed-path counts on five real Kempe classes.

The proof in SpinGap.lean is independent of this check. The missing centre is
omitted (no dummy label). All 24 colour names are restored for every row.
"""
from itertools import permutations

from mesh import check, require
from projection import G22, NET, by_masks, component, labels, orbits


def audit(g, x, part):
    rim = g[x]
    require(len(rim) == 5)
    n = e = 0
    counters = [[0] * 4 for _ in range(5)]
    for f in sorted(part):
        require(len(set(f) - {4}) >= 3)
        for names in permutations(range(4)):
            row = tuple((names + (4,))[v] for v in f)
            n += 1
            e += len({row[j] for j in rim}) < 4
            for k, table in enumerate(counters):
                i, a, c, d, b = rim[k:] + rim[:k]
                same = row[a] == row[b]
                table[0] += same
                if row[a] > 1 or b not in component(g, row, {0, 1}, a):
                    continue
                table[1] += same
                table[2] += not same
                table[3] += same and row[i] > 1
    for m, s, d, w in counters:
        require(n + 6*s == 4*m + 6*d)
        require(n + 24*w == 18*s + 6*d)
        require(6*s == m + 6*w)
        if not e:
            require(n == 30*s and d == 2*s)
    m, s, d, w = map(sum, zip(*counters))
    require(m == n + e and n + 6*s == 4*e + 6*d)
    require(6*(2*s-d) == 5*e + 6*w and d <= 2*s)
    require((4*e >= n) == (s >= d))
    require((e > 0) == (d < 2*s) == any(t[2] < 2*t[1] for t in counters))
    return (n, e, s, d, w, counters)


def examples():
    for g, x in [(NET, 9), (G22, 15)]:
        check(g)
        family = labels(g, x)
        parts = set(orbits(g, family))
        require(parts == set(by_masks(family)))
        for n, e, s, d, w, cuts in sorted(audit(g, x, part) for part in parts):
            yield len(g), x, n, e, s, d, w, cuts


if __name__ == "__main__":
    print("vertices x N E S D W | individual (M S D W)")
    for record in examples():
        print(*record)
