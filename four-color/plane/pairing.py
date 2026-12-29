"""Choose a starting column and pairs, then replay in the opposite order.

The search tries two column orders and actual seeds. A failed try is
inconclusive. The verifier checks the successful choices from scratch.
"""
from dataclasses import dataclass
from itertools import product
from math import prod
from mesh import read, require
from pin_example import coordinates, evaluate, read_colour
from prescribe import TWELVE, SMALL, TWENTY_SEVEN, SECOND, add

EIGHTEEN = read("bcdef,afghc,abhid,acijke,adklmnf,aengb,bfnoh,bgopic,chpjd,"
                "dipqk,djqle,ekqrm,elron,emogf,gnmrph,horqji,jprlk,lqpom")
FOUR = (0, 6, 9, 11)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True)) % 3


@dataclass(frozen=True)
class Chain:
    seed: int
    spare: int
    rows: tuple
    pairs: tuple
    probe: tuple


def construct(cols, backwards, seed):
    k = len(cols[0])
    scan = range(len(cols))
    if backwards:
        scan = scan[::-1]
    support = [{i for i, a in enumerate(col) if a % 3} for col in cols]
    rows = sorted(support[seed])
    if len(rows) != 2:
        return None
    # rows[0] is the omitted face. At rows[1] the initial reading is 1.
    y = [0] * k
    y[rows[1]] = 1
    pairs = []
    used = {seed}
    while len(rows) < k:
        first = {}
        for j in scan:
            new = support[j].difference(rows)
            if len(new) != 1:
                continue
            x, = new
            # Each of the two nonzero residues is its own inverse.
            avoid = -dot(y, cols[j]) * cols[j][x] % 3
            if x in first:
                i, old = first[x]
                y[x] = (-avoid - old) % 3
                pairs.append((i, j))
                rows.append(x)
                used.update((i, j))
                break
            first[x] = j, avoid
        else:
            return None
    for spare in range(len(cols)):
        if spare not in used and dot(y, cols[spare]):
            return Chain(seed, spare, tuple(rows), tuple(pairs), tuple(y))
    return None


def verify(cols, cert):
    c = cert
    k = len(cols[0])
    require(all(len(v) == k and sum(v) % 3 == 0 for v in cols))
    require(sorted(c.rows) == list(range(k)) and len(c.pairs) == k - 2)
    used = [c.seed, c.spare] + [j for pair in c.pairs for j in pair]
    require(len(used) == len(set(used)) == 2 * (k - 1))
    require(set(used) <= set(range(len(cols))))
    y = c.probe
    require(y[c.rows[0]] == 0 and y[c.rows[1]] == 1)
    require(cols[c.seed][c.rows[1]] % 3 and dot(y, cols[c.spare]))
    require(not any(cols[c.seed][r] % 3 for r in c.rows[2:]))
    for pos, (i, j) in enumerate(c.pairs, 2):
        p = c.rows[pos]
        require(all(cols[a][p] % 3 for a in (i, j)))
        require(not any(cols[a][r] % 3 for a in (i, j) for r in c.rows[pos + 1:]))
        # Scale j by d, so the two coefficients in row p become equal.
        d = cols[i][p] * cols[j][p] % 3
        require((dot(y, cols[i]) + d * dot(y, cols[j])) % 3 == 0)
    return sorted(set(range(len(cols))).difference(used))


def replay(cols, c, target, fixed):
    outside = verify(cols, c)
    require(set(fixed) == set(outside) and set(fixed.values()) <= {-1, 1})
    todo = target
    assigned = dict(fixed)
    for j, s in fixed.items():
        todo = add(todo, cols[j], -s)
    for s in (1, -1):
        new = add(todo, cols[c.spare], -s)
        if dot(c.probe, new):
            todo = new
            assigned[c.spare] = s
            break
    require(dot(c.probe, todo))
    for pos in reversed(range(2, len(c.rows))):
        i, j = c.pairs[pos - 2]
        for s, t in product((1, -1), repeat=2):
            new = add(add(todo, cols[i], -s), cols[j], -t)
            if new[c.rows[pos]] == 0 and dot(c.probe, new):
                todo = new
                assigned[i], assigned[j] = s, t
                break
        else:
            raise ArithmeticError("no live pair")
    p = c.rows[1]
    x = todo[p] * cols[c.seed][p] % 3
    require(x != 0)
    assigned[c.seed] = 1 if x == 1 else -1
    todo = add(todo, cols[c.seed], -assigned[c.seed])
    require(not any(todo[r] for r in c.rows[1:]))
    return [assigned[j] for j in range(len(cols))]


def demo(g, pins):
    cols = coordinates(g, pins)[0]
    for backwards in (False, True):
        for seed in range(len(cols)):
            c = construct(cols, backwards, seed)
            if c is None:
                continue
            outside = verify(cols, c)
            print(len(g), "pins", pins, "columns", len(cols), c)
            print("  readings", [dot(c.probe, col) for col in cols])
            for target in product(range(3), repeat=len(pins) - 1):
                y = list(target)
                y.insert(c.rows[0], 0)
                replay(cols, c, tuple(y), {j: 1 for j in outside})
            print("  targets checked", 3 ** (len(pins) - 1))
            for pattern in product((1, -1), repeat=len(outside)):
                fixed = dict(zip(outside, pattern, strict=True))
                choice = replay(cols, c, (0,) * len(pins), fixed)
                require(all(choice[i] == fixed[i] for i in outside))
                totals, flux = evaluate(g, pins, choice)
                require(all(x % 3 == 0 for x in totals))
                colours = read_colour(g, pins, flux)
                if -1 not in pattern:
                    print("  signs", "".join("+" if s == 1 else "-" for s in choice))
                    print("  sums", totals, "colouring", colours)
            print("  outside settings checked at zero", 2 ** len(outside))
            return
    raise ValueError("no certificate in this search")


def phase(n):
    return (0, 1, -1)[n % 3]


def echo(cols, c):
    def signal(u):
        return phase(u) if len(cols) % 2 else (2, -1, -1)[u % 3]
    return sum(prod(phase(dot(y, col)) for col in cols) * signal(dot(y, c))
               for y in product(range(3), repeat=len(c)))


def integer_demo():
    cols = [v[:-1] for v in coordinates(EIGHTEEN, FOUR)[0]]
    states = list(product(range(3), repeat=3))
    records = [(y, prod(phase(dot(y, col)) for col in cols)) for y in states]
    visible = [(y, v) for y, v in records if v]
    print(18, "pins", FOUR, "columns", cols)
    print("  visible", visible)
    require(len(cols) == 4 and len(visible) == 6 and sum(v for _, v in visible) == -6)
    todo = (0, 0, 0)
    choice = []
    history = [echo(cols, todo)]
    for i, col in enumerate(cols):
        for s in (1, -1):
            nxt = add(todo, col, -s)
            value = echo(cols[i+1:], nxt)
            if value:
                choice.append(s)
                history.append(value)
                todo = nxt
                break
        else:
            raise ArithmeticError("both children vanished")
    require(not any(todo))
    sums, flux = evaluate(EIGHTEEN, FOUR, choice)
    require(all(t % 3 == 0 for t in sums))
    print("  echoes", history, "choices", choice, "sums", sums)
    print("  colouring", read_colour(EIGHTEEN, FOUR, flux))


if __name__ == "__main__":
    integer_demo()
    demo(TWELVE, SMALL)
    demo(TWENTY_SEVEN, SECOND)
