"""An exact integer calculation for a boundary word. No input to Lean.

Use colours 0,1,2,3, with first bit colour//2 and second bit colour%2.
The first bit selects one of the two fixed pairs {0,1}, {2,3}.
"""

from collections import defaultdict
from itertools import product
from math import factorial


def kernel(word):
    """Compute arcKernel by summing the heights, without listing partitions."""
    current = {0: 1}
    for colour in word:
        if colour not in range(4):
            raise ValueError("a colour must be in 0..3")
        x, y = divmod(colour, 2)
        layer = defaultdict(int)
        for h, value in current.items():
            incoming = x ^ (h % 2)
            if incoming and not h:
                continue
            factor = -h if incoming else h + 2
            for outgoing in (0, 1):
                sign = -1 if y and incoming != outgoing else 1
                layer[h + outgoing - incoming] += value * factor * sign
        current = layer
    return current.get(0, 0)


def both(word):
    return kernel(word) + kernel([v ^ 2 for v in word])


def direct(word):
    """Read the two binary sequences literally, including their final balance."""
    total = mass = 0
    for flags in product(range(4), repeat=len(word)):
        h, weight, matches, sign = 0, 1, True, 1
        for v, f in zip(word, flags):
            incoming, outgoing = divmod(f, 2)
            weight *= -h if incoming else h + 2
            matches &= (incoming ^ (h % 2)) == v // 2
            if v % 2 and incoming != outgoing:
                sign = -sign
            h += outgoing - incoming
        if h == 0:
            mass += abs(weight)
            if matches:
                total += sign * weight
    return total, mass


def rows(n, edges):
    before = [[] for _ in range(n)]
    for a, b in edges:
        if not (0 <= a < b < n):
            raise ValueError("orient each edge by increasing label")
        before[b].append(a)
    row = []

    def add():
        j = len(row)
        if j == n:
            yield tuple(row)
            return
        busy = {row[i] for i in before[j]}
        for c in range(4):
            if c not in busy:
                row.append(c)
                yield from add()
                row.pop()

    yield from add()


def linked(row, edges, a, b, pair):
    if row[a] not in pair or row[b] not in pair:
        return False
    seen, stack = {a}, [a]
    while stack:
        x = stack.pop()
        for y, z in edges:
            if x == z:
                y, z = z, y
            if x == y and z not in seen and row[z] in pair:
                seen.add(z)
                stack.append(z)
    return b in seen


def check(label, n, edges, boundary):
    a, b = boundary[0], boundary[-1]
    count = hits = sub = total = negative = 0
    for row in rows(n, edges):
        count += 1
        v = both([row[i] for i in boundary])
        total += v
        if linked(row, edges, a, b, {row[a] & 2, (row[a] & 2) + 1}):
            hits += 1
            sub += v
            negative += int(v < 0)
    if not (total == sub == 2 * count <= factorial(len(boundary) + 1) * hits):
        raise ArithmeticError(label)
    print(label, count, hits, negative, sub)


def restriction():
    # All six positions avoid colour 3. Two triangles share a quadrilateral.
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5), (1, 5), (2, 4)]
    for limit in (4, 3):
        count = hits = 0
        for row in rows(6, edges):
            if max(row) < limit:
                count += 1
                hits += any(linked(row, edges, 0, 3, {row[0], c}) for c in range(limit))
        print("allowed", limit, "rows", count, "link by some pair", hits)
        if not count or (hits > 0) != (limit == 4):
            raise ArithmeticError("restriction")


if __name__ == "__main__":
    for n in range(1, 5):
        for word in product(range(4), repeat=n):
            if direct(word) != (kernel(word), factorial(n + 1)):
                raise ArithmeticError(word)
    print("example, rows, linked in fixed projection, negative linked, signed sum")
    for n in range(2, 9):
        path = [(i, i + 1) for i in range(n - 1)]
        check("path-" + str(n), n, path, range(n))
        if n >= 3:
            fan = path + [(i, n) for i in range(n)]
            check("fan-" + str(n), n + 1, fan, range(n))
    restriction()
