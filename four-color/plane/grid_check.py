"""Reproduce the small examples in GRID.md and FIXED.md with Python 3.
The tests inspect individual graphs. No example, count or program output
is an assumption of the Lean proofs.
"""
from itertools import combinations, permutations, product

from sign_distance import ROWS as BASE

ICO = 'bcdef,afghc,abhid,acije,adjkf,aekgb,bfklh,bglic,chljd,dilke,ejlgf,gkjih'
OTHER = ('bcdefg,aghic,abijd,acjke,adklf,aelmg,afmhb,bgmni,bhnjc,'
         'cinokd,djole,ekomf,flonhg,hmoji,jnmlk')
PALETTE = '0123'


def sphere(rows):
    """Check the rotation system. Each directed edge has one incident face."""
    h = [[ord(x)-97 for x in row] for row in rows.split(',')]
    n = len(h)
    arcs = {(i, j) for i, row in enumerate(h) for j in row}
    assert sum(map(len, h)) == len(arcs) == 6*n-12
    assert min(map(len, h)) >= 5
    for i, j in arcs:
        assert 0 <= j < n and i != j and (j, i) in arcs
        k = h[j][(h[j].index(i)+1) % len(h[j])]
        assert i == h[k][(h[k].index(j)+1) % len(h[k])]
        assert j == h[i][(h[i].index(k)+1) % len(h[i])]
    seen = {0}
    for _ in h:
        seen |= {j for i in seen for j in h[i]}
    assert len(seen) == n and n-len(arcs)//2+len(arcs)//3 == 2
    return list(map(set, h))


def edges(h):
    return [(i, j) for i, row in enumerate(h) for j in sorted(row) if i < j]


def isolated(h, z, x, y):
    assert len(z) == len(h) and set(z) <= set(PALETTE)
    return (y in h[x] and all(z[i] != z[j] for i, j in edges(h))
            and all(z[i] not in {z[x], z[y]}
                    for i in (h[x] | h[y]) - {x, y}))


def triangle_test(h, x, y):
    near = (h[x] | h[y]) - {x, y}
    forced = {v for v, row in enumerate(h) if any(
        k in h[j] for j, k in combinations(row & near, 2))}
    return any(j in h[i] and k in h[i] & h[j]
               for i, j, k in combinations(forced, 3))


def bad(h, y, c):
    i = len(c)
    if i == len(h):
        yield c
        return
    for v in c[0] if i == y else PALETTE:
        if all(c[j] != v for j in h[i] if j < i and (j != 0 or i != y)):
            yield from bad(h, y, c+v)


def distance(z, t):
    return sum(a != b for a, b in zip(z, t))


def sites(z, t):
    return {i for i, (a, b) in enumerate(zip(z, t)) if a == b}


def matches(z, t, x=0):
    occupied = set(zip(z, t))
    return any(p[int(z[x])] == t[x] and set(zip(PALETTE, p)) <= occupied
               for p in permutations(PALETTE))


def sample(rows, y, expected):
    h = sphere(rows)
    assert y in h[0]
    records = [list(bad(h, y, a)) for a in PALETTE]
    m = min(distance(z, t) for z, t in product(*records[:2]))
    roots = [(z, t) for z, t in product(*records[:2]) if distance(z, t) == m]
    assert (len(records[0]), m, len(roots)) == expected
    assert all(len(r) == expected[0] for r in records)
    sizes = set()
    for z, t in roots:
        fixed = sites(z, t)
        border = [i for i, row in enumerate(h) if i not in fixed and any(
            j in h[k] for j, k in combinations(row & fixed, 2))]
        assert len(fixed)*5 > 2*(len(h)-2) and border
        groups = [[l for l in r if all(l[i] == z[i] for i in fixed)]
                  for r in records]
        a, b, u, v = groups
        assert a and b and not u and not v
        assert all(sites(e, f) == fixed for e, f in product(a, b))
        assert all(all(z[i] == l[i] for i in border) for l in a)
        assert all(all(t[i] == l[i] for i in border) for l in b)
        sizes.add((len({z[i] for i in fixed}), len(a), len(b), len(border)))
    print(len(h), 'edge', (0, y), 'per mark / minimum / pairs', expected,
          'fixed hues / refills / border', sorted(sizes))
    return roots, records


def centers(h):
    """Join old vertices to face centres and join centres across old edges."""
    faces = sorted({tuple(sorted((i, j, k))) for i, j in edges(h)
                    for k in h[i] & h[j]})
    n = len(h)
    assert len(faces) == 2*n-4
    g = [set() for _ in range(n+len(faces))]
    for j, f in enumerate(faces, n):
        for i in f:
            g[i].add(j)
            g[j].add(i)
        for i, other in enumerate(faces, n):
            if len(set(f) & set(other)) == 2:
                g[i].add(j)
    assert all(len(g[i]) == (5 if i < n else 6) for i in range(len(g)))
    assert all(len(g[i] & g[j]) == 2 for i, j in edges(g))
    assert all(j >= n for i, j in edges(g))
    assert len(g) == 32 and len(edges(g)) == 90
    return g


def main():
    if not __debug__:
        raise SystemExit('Use Python without -O. Checks depend on assert.')
    h = sphere(ICO)
    assert all(triangle_test(h, i, j) for i, j in edges(h))
    roots, records = sample(ICO, 1, (48, 4, 4))
    assert ('001231323021', '110230323021') in roots
    assert all(matches(z, t) for z, t in product(*records[:2]))
    # This colouring is included so the failed isolated-edge test
    # cannot be confused with failure of four-colourability.
    good = '102023131302'
    assert all(good[i] != good[j] for i, j in edges(h))
    roots, _ = sample(BASE, 2, (114, 2, 8))
    assert all(not matches(z, t) for z, t in roots)
    for z, t in roots:
        assert isolated(sphere(BASE), z[:2]+t[2]+z[3:], 0, 2)
    roots, _ = sample(OTHER, 1, (72, 4, 12))
    assert ('002323213101023', '112323230101023') in roots
    assert all(matches(z, t) for z, t in roots)
    g = centers(h)
    assert isolated(g, '33313333203301202220012301110012', 12, 13)
    print('Checked the 30 edge obstructions, the mixed-parity example,',
          'and its working edge 12-13.')


if __name__ == '__main__':
    main()
