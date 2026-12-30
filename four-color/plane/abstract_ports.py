"""Small witnesses about abstract cyclic orders, with no graph realization claimed.

Run with Python 3.10+ and the standard library. This test is independent of Lean.
"""
from functools import lru_cache


RED = ('12 34 56', '02 34 56', '01 34 56', '04 12 56', '01 26 35', '01 26 34', '01 25 34')
BLUE = ('16 23 45', '06 23 45', '06 13 45', '06 15 24', '06 15 23', '06 14 23', '05 14 23')
P = (0, 6, 10, 3, 7, 11, 4, 1, 8, 5, 12, 9, 2)


def test_pairs(rows):
    pairs = set()
    for omitted, row in enumerate(rows):
        parsed = [tuple(map(int, pair)) for pair in row.split()]
        assert sorted(x for pair in parsed for x in pair) == [x for x in range(7) if x != omitted]
        for a, b in parsed:
            assert a < b
            assert all(not (a < c < b < d) for c, d in parsed)
            pairs.add((a, b))
    return pairs


@lru_cache(None)
def ascending_pairs(values):
    """Noninterlacing pairs, each earlier value smaller than the later one."""
    if not values:
        return ()
    for j in range(1, len(values), 2):
        if values[0] >= values[j]:
            continue
        left = ascending_pairs(values[1:j])
        right = ascending_pairs(values[j+1:])
        if left is not None and right is not None:
            return ((values[0], values[j]),) + left + right
    return None


def test_order(p):
    n = len(p)
    assert sorted(p) == list(range(n))
    steps = [(p[(j+1) % n] - p[j]) % n for j in range(n)]
    assert sum(steps) % n == 0
    for i in range(n):
        values = tuple((p[(i+k) % n] - p[i]) % n for k in range(1, n))
        witness = ascending_pairs(values)
        assert witness is not None
        assert sorted(t for a in witness for t in a) == list(range(1, n))
        ix = {x: j for j, x in enumerate(values)}
        for a, b in witness:
            assert a < b and ix[a] < ix[b]
            assert all(not (ix[a] < ix[c] < ix[b] < ix[d]) for c, d in witness)
    print('steps', steps, 'turns', sum(steps)//n, 'pivots', n)
    return sum(steps)//n


if __name__ == '__main__':
    assert test_pairs(RED).isdisjoint(test_pairs(BLUE))
    print('7 ports, 2 families of 7 pairings, no common pair')
    # The two sides can nevertheless drop the same four ports.
    left = set(RED[6].split()) - {'01'}
    right = set(BLUE[0].split()) - {'16'}
    assert set(''.join(left)) == set(''.join(right)) == set('2345')
    assert test_order(P) == 7
    assert test_order(tuple(-x % 13 for x in P)) == 6
