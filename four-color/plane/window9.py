"""Exact integer check of a synthetic nine-position table. Python 3.10+.

No planar graph is used to generate these counts. The linear prefix identities
hold, but there is no noncrossing, exchange-closed family realising them.
The data file was found by a floating-point linear programme. This verifier
does not use its solver or rely on a numerical tolerance.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations
from pathlib import Path


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def canon(t):
    ids = {}
    return tuple(ids.setdefault(x, len(ids)) for x in t)


def table():
    norm = {}
    for line in Path(__file__).with_name("window9.txt").read_text("ascii").splitlines():
        code, value = line.split()
        t = tuple(map(int, code))
        require(len(t) == 9 and set(t) == set(range(4)), "palette")
        require(all(t[i - 1] != t[i] for i in range(9)), "rim")
        require(t == canon(t) and t not in norm and int(value) > 0, "data")
        norm[t] = int(value)
    require(len(norm) == 391 and sum(norm.values()) == 6720, "size")
    labelled = Counter()
    for t, v in norm.items():
        for sigma in permutations(range(4)):
            word = tuple(sigma[x] for x in t)
            require(word not in labelled, "orbit overlap")
            labelled[word] = v
    require(sum(labelled.values()) == 24 * sum(norm.values()), "factor")
    return labelled


def check_prefix(count, flip, start, direction):
    # For each actual row, scatter its weight to the target immediately
    # before and after each flip. Include targets that are improper or absent.
    order = [(start + direction * j) % 9 for j in range(9)]
    diff = [Counter(), Counter()]
    for t, v in count.items():
        u = list(t)
        for i in order:
            dest = diff[int(u[i] not in (0, flip))]
            dest[tuple(u)] -= v
            u[i] ^= flip
            dest[tuple(u)] += v
    require(all(x == 0 for d in diff for x in d.values()), "prefix violation")


def check_window(count):
    w = tuple(map(int, "010210231"))
    lane = tuple(x % 2 for x in w)
    require(lane[:3] == (0, 1, 0) and count[w] == 4, "target")
    peers = set()
    for i in range(1, 8):
        for end in range(i + 1, 9):
            if len(set(lane[i:end])) > 1:
                break
            peers.add(w[:i] + tuple(x ^ 2 for x in w[i:end]) + w[end:])
    require(peers and w not in peers, "windows")
    total = sum(count[t] for t in peers)
    require(total == 0, "expected separation")
    print("source", count[w], "possible interior intervals", len(peers), "combined mass", total)


def main():
    count = table()
    # Also test the third split obtained by exchanging the colour names.
    for flip in (1, 2, 3):
        for start in range(9):
            for direction in (1, -1):
                check_prefix(count, flip, start, direction)
    print("prefix OK for 3 pairings, 9 cuts, both directions, both lane indicators")
    single = sum(v for w, v in count.items() if w.count(w[0]) == 1)
    whole = sum(count.values())
    require(single == 4056 * 24 and 5 * single > 3 * whole, "ratio")
    print("single at 0", single, "total", whole, "ratio", Fraction(single, whole))
    check_window(count)


if __name__ == "__main__":
    main()
