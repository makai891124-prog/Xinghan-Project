"""Run python -B even_demo.py. No external packages or input files.
Check the integer identities of EVEN-REGIONS.md and LOOP-SUM.md. The
nonplanar control deliberately separates the count from its planar formula.
"""
from collections import Counter

from cut_demo import count_proper, graphs, walsh
from wall_demo import components, from_rotation, wall_bits


def borders(n, edges, labels, parts):
    out = [0] * parts
    deg = [0] * n
    for a, b in edges:
        deg[a] += 1
        deg[b] += 1
        if labels[a] != labels[b]:
            out[labels[a]] += 1
            out[labels[b]] += 1
    odd = [0] * parts
    for i, k in enumerate(deg):
        odd[labels[i]] += k % 2
    assert all((p - q) % 2 == 0 for p, q in zip(out, odd))
    assert sum(out) % 2 == 0
    return out


def compute(name, n, edges, planar=True):
    bits = wall_bits(n, edges)
    k = 2*n - 4
    assert len(edges) == 3*n - 6 and max(map(int.bit_count, bits)) == k
    mass = [0] * (k+1)
    cuts = {x for x, wall in enumerate(bits) if wall.bit_count() == k}
    good = Counter()
    clean = [0] * len(bits)
    leaks = []
    for x in sorted(cuts):
        comp, parts, legal = components(n, edges, x)
        out = borders(n, edges, comp, parts)
        odd = sum(v % 2 for v in out)
        assert odd % 2 == 0
        good[(parts, odd)] += 1
        if legal:
            assert odd == 0
        if not legal and odd == 0:
            leaks.append(x)
        row = [0] * (k+1)
        for wall in bits:
            if not (wall & ~bits[x]):
                row[wall.bit_count()] += 1
        assert row == row[::-1] and sum(row) == 2**parts
        sign = sum(row[::2]) - sum(row[1::2])
        assert sign == (2**parts if not odd else 0)
        clean[x] = sign
        for i, c in enumerate(row):
            mass[i] += c
    count = count_proper(n, edges)
    positive, negative = sum(mass[::2]), sum(mass[1::2])
    assert mass == mass[::-1] and positive - negative == sum(clean)
    spectrum = walsh([int(i in cuts) for i in range(1 << n)])
    assert sum(s**3 for s in spectrum) == count * (1 << n)
    if planar:
        assert not leaks and positive - negative == count
    else:
        assert leaks and positive > negative and count == 0
    print(name, 'max', len(cuts), 'pass', sum(v > 0 for v in clean),
          'signs', positive, negative, 'difference', positive - negative,
          'direct', count)
    print('  by size', mass)
    print('  by (components,odd)', sorted(good.items()))
    return clean, mass


if __name__ == '__main__':
    for name, n, edges in graphs():
        compute(name, n, edges, not name.startswith('nonplanar'))
    n, edges = from_rotation('bcde,aefgc,abghid,acie,adifb,beihg,bfhc,cgfi,chfed')
    sums, _ = compute('nine points', n, edges)
    for s in ('010110010', '010100011'):
        x = int(s[::-1], 2)
        labels, k, ok = components(n, edges, x)
        blocks = [tuple(i+1 for i in range(n) if labels[i] == j) for j in range(k)]
        print(' ', s, list(zip(blocks, borders(n, edges, labels, k))), 'signed', sums[x])
        assert ok == (sums[x] == 8) == (s == '010110010')
    n, edges = from_rotation('bcdefg,aghic,abijd,acjke,adklf,aelmg,afmhb,bgmni,bhnjc,'
                             'cinokd,djole,ekomf,flonhg,hmoji,jnmlk')
    compute('fifteen points', n, edges)
