"""Independent audit on fixed examples and tiny generated inputs. No theorem by sampling.

The constructor in probe.py never imports this file. Only this test enumerates
colorings and matchings. Each matching is tried with every possible alternating
cycle left in place. The comparison uses exact F4 arithmetic throughout.
"""
from itertools import combinations, product
from random import Random
import json
from probe import Return, combine, nonzero_turn
from examples import cases

ROOTS = (1, 2, 3)  # 1, w, w^2 = w+1. Addition is XOR.


def tait(g):
    if any(len(set(t)) != 3 for t in g.stars):
        return
    neighbors = [set() for _ in range(g.n)]
    for v in g.stars:
        for e in v:
            neighbors[e].update(v)
            neighbors[e].remove(e)
    colors = [-1]*g.n

    def go(todo):
        if not todo:
            yield tuple(colors)
            return
        options = {e: {0, 1, 2} - {colors[x] for x in neighbors[e]} for e in todo}
        x = min(todo, key=lambda k: (len(options[k]), k))
        for z in sorted(options[x]):
            colors[x] = z
            yield from go(todo - {x})
        colors[x] = -1

    yield from go(set(range(g.n)))


def direct(states, d):
    r = 0
    for c in states:
        r ^= ROOTS[sum(x*y for x, y in zip(c, d)) % 3]
    return r


def matchings(g):
    """Each returned row lists the even cycles off one perfect matching."""
    if any(len(set(t)) != 3 for t in g.stars):
        return
    ends = [[] for _ in range(g.n)]
    for v, t in enumerate(g.stars):
        for e in t:
            ends[e].append(v)

    def other(v, e):
        a, b = ends[e]
        return a if v == b else b

    def go(todo, chosen):
        if todo:
            x = min(todo)
            for e in g.stars[x]:
                y = other(x, e)
                if y in todo:
                    yield from go(todo - {x, y}, chosen | {e})
            return
        unseen = set(range(len(g.stars)))
        cycles = []
        while unseen:
            x = start = min(unseen)
            prev = None
            cycle = []
            while x in unseen:
                unseen.remove(x)
                f = next(e for e in g.stars[x] if e != prev and e not in chosen)
                cycle.append(f)
                x, prev = other(x, f), f
            assert start == x
            if len(cycle) % 2:
                return
            cycles.append(cycle)
        yield cycles
    yield from go(set(range(len(g.stars))), set())


def alternate(g, rows, d):
    if any(t % 3 for t in d[g.n-g.circles:]):
        return 0
    return sum(all((sum(d[x] for x in c[::2]) - sum(d[x] for x in c[1::2])) % 3
                   for c in cycles) for cycles in rows) % 2


def compare(g, rng, full=False):
    record = g.record(include_binary=full)
    states = list(tait(g))
    rows = list(matchings(g))
    assert len(states) == 3**g.circles * sum(2**len(c) for c in rows)
    assert bool(states) == bool(record['sparse_support'])
    tests = {tuple(0 for _ in range(g.n))}
    if states:
        tests.add(record['mark'])
    if record.get('lightest_binary') is not None:
        tests.add(record['lightest_binary'])
    if full and g.n <= 6:
        tests.update(product(range(3), repeat=g.n))
    for _ in range(80 if full else 10):
        d = [rng.randrange(15) for _ in range(g.n)]
        if d and rng.randrange(2):
            d[0] -= sum(d) % 3
            d[0] %= 3
        tests.add(tuple(d))
    for d in tests:
        z = g.read(d)
        assert z == direct(states, d) == alternate(g, rows, d)
        if sum(d) % 3:
            assert not z
        if g.stars:
            a = list(d)
            t = rng.choice(g.stars)
            for e in t:
                a[e] += 1
            assert z == g.read(a)
            x, y, _ = t
            b = list(a)
            a[x] += 1
            a[y] -= 1
            b[x] -= 1
            b[y] += 1
            assert z == g.read(a) ^ g.read(b)
    return len(states), len(rows), len(tests)


def audit():
    rng = Random(810544)
    for n in range(1, 6):
        for v in product(range(3), repeat=n):
            p = nonzero_turn(v)
            for a in range(1 << (n-1)):
                s = v[0] + sum((-k if a >> i & 1 else k) for i, k in enumerate(v[1:]))
                assert (s % 3 != 0) == (sum(a & m == m for m in p) % 2 == 1)
    fixtures = cases()
    fixtures['mixed'] = Return(fixtures['theta'].stars, circles=2)
    answers = {name: compare(g, rng, True) for name, g in fixtures.items()}
    assert answers['dodecahedron'][0] == 60
    assert sum(fixtures['dodecahedron'].lightest_binary()) == 3
    assert fixtures['theta'].lightest_binary() is None
    assert fixtures['Petersen_nonplanar'].period['before'] == 54
    for _ in range(12):
        for g in fixtures.values():
            perm = list(range(g.n-g.circles))
            rng.shuffle(perm)
            v = [tuple(perm[e] for e in rng.sample(t, 3)) for t in g.stars]
            rng.shuffle(v)
            q = Return(v, circles=g.circles)
            d = q.mark()
            assert bool(d is not None) == bool(g.support())
            if d is not None:
                assert g.read(tuple(d[i] for i in perm)+d[len(perm):]) == 1
    for bad in [[(0, 1, 2)], [(0, 1), (0, 1)], [(1, 2, 3)]*2]:
        try:
            Return(bad)
        except ValueError:
            continue
        raise AssertionError("invalid input was accepted")
    trials = total = 0
    for n in range(2, 12, 2):
        for _ in range(40):
            bag = list(range(3*n//2))*2
            rng.shuffle(bag)
            g = Return([tuple(bag[i:i+3]) for i in range(0, 3*n, 3)])
            total += compare(g, rng)[2]
            trials += 1
    return dict(columns=['Tait states', 'matchings with even complement', 'dot tests'],
                fixtures=answers, generated=trials, generated_dot_tests=total,
                relabelings=12*len(fixtures))


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
