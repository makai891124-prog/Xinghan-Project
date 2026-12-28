"""Compress chronological left multiplication by octonion basis units.

Bits 0..2 = position shift, 3..5 = linear sign, 6 = common sign.
The 7 bits are information content, not a memory claim about Python objects.
No simulator, network, training or quantum access is needed here.
"""
from collections import deque
from itertools import product
import json
from random import Random

ROWS = (0, 1, 3, 6, 7, 4, 5, 2)


def dot(i, j):
    return (i & j).bit_count() & 1


def letter(i):
    if type(i) is not int or not 0 <= i < 8:
        raise ValueError("a basis label must be 0..7")
    return i | (ROWS[i] << 3) | ((i == 7) << 6)


def after(p, q):
    """Compose p after q, both already in the fixed sign convention."""
    if not (0 <= p < 128 and 0 <= q < 128):
        raise ValueError("two seven-bit words required")
    return p ^ q ^ (dot((p >> 3) & 7, q & 7) << 6)


def decode(p, x, neg=False):
    """Return (label,negative sign) in the original Cayley-Dickson basis."""
    if not (0 <= p < 128 and 0 <= x < 8):
        raise ValueError("seven-bit action, three-bit input required")
    out = (p & 7) ^ x
    sign = bool(neg) ^ (x == 7) ^ bool(p >> 6) ^ bool(dot(p >> 3, x)) ^ (out == 7)
    return out, sign


def encode(word):
    u = 0
    for i in word:
        u = after(letter(i), u)
    return u


def reduce_tree(word):
    layer = [letter(i) for i in word]
    if not layer:
        return 0
    while len(layer) > 1:
        layer = [after(q, p) for p, q in zip(layer[::2], layer[1::2])] + (
            [layer[-1]] if len(layer) % 2 else [])
    return layer[0]


def short(p):
    """A direct algebraic inverse. No table search, at most three letters."""
    if type(p) is not int or not 0 <= p < 128:
        raise ValueError("seven-bit action required")
    # Invert the first six columns (i, ROWS[i]) over F2.
    cols = (0b110011, 0b101001, 0b100100, 0b011101, 0b010110, 0b001111)
    flags = [dot(p, c) for c in cols] + [0]
    complement = sum(flags) > 3
    word = [i for i, f in enumerate(flags, 1) if bool(f) != complement]
    if encode(word) >> 6 != p >> 6:
        if len(word) < 2:
            word += [1, 1]
        else:
            word[0], word[1] = word[1], word[0]
    return tuple(word)


def shortest():
    """Breadth-first exploration of this small action group, independent of Lean."""
    paths = {0: ()}
    queue = deque([0])
    while queue:
        p = queue.popleft()
        for i in range(1, 8):
            q = after(letter(i), p)
            if q not in paths:
                paths[q] = paths[p]+(i,)
                queue.append(q)
    return paths


def cd(x, y):
    if len(x) == 1:
        return (x[0]*y[0],)
    n = len(x)//2
    a, b, c, d = x[:n], x[n:], y[:n], y[n:]
    def conj(k):
        return k[:1]+tuple(-v for v in k[1:])
    return (tuple(v-w for v, w in zip(cd(a, c), cd(conj(d), b)))
            + tuple(v+w for v, w in zip(cd(d, a), cd(b, conj(c)))))


def vector(i, neg=False):
    return tuple((-1 if neg else 1) if i == j else 0 for j in range(8))


def check():
    basis = [vector(i) for i in range(8)]
    wrong = sum(cd(x, cd(y, z)) != cd(cd(x, y), z)
                for x, y, z in product(basis, repeat=3))
    assert wrong == 168
    assert decode(encode((4, 2, 1)), 0) == (7, True)
    paths = shortest()
    assert len(paths) == 128
    positions, relative, signed = set(), set(), set()
    for h, word in paths.items():
        assert h == encode(word) == reduce_tree(word) == encode(short(h))
        assert len(word) == len(short(h)) <= 3
        table = tuple(decode(h, x) for x in range(8))
        positions.add(tuple(x for x, _ in table))
        relative.add(tuple((x, s ^ table[0][1]) for x, s in table))
        signed.add(table)
        for x in range(8):
            state = basis[x]
            for i in word:
                state = cd(basis[i], state)
            assert state == vector(*table[x])
    assert (len(positions), len(relative), len(signed)) == (8, 64, 128)
    for p, q, x in product(paths, paths, range(8)):
        assert decode(after(p, q), x) == decode(p, *decode(q, x))
    rng = Random(1729)
    for _ in range(128):
        word = [rng.randrange(8) for _ in range(rng.randrange(1025))]
        assert encode(word) == reduce_tree(word)
    return dict(position=len(positions), relative=len(relative), signed=len(signed),
                compositions=128*128*8, triple_mismatches=wrong,
                max_shortest_length=max(map(len, paths.values())),
                random_words=128)


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
