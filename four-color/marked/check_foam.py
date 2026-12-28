"""Independent closed-foam calculation for checking small examples.

Rebuild individual disk facets with fresh identities. Enumerate their admissible
colors only here, after the certificate has been chosen. Count cells in each
bicolored surface. Clear a common Vandermonde denominator over F2[X,Y,Z]
and compare the entire numerator and denominator as polynomials.
"""
from itertools import combinations, product
import json
from foam import DODECA, THETA, TETRA, Certificate, find, verify, faces, check, indices
from examples import cases


def cells(vs, steps):
    edge = {}
    cups, seam, tetra = [], [], []
    disks = []
    def fresh():
        disks.append(len(disks))
        return disks[-1]
    for m in steps[::-1]:
        if m[0] == 'zip':
            _, e, a, d, b, c = m
            for x, y in ((a, d), (b, c)):
                if x == y:
                    edge[x] = fresh()
                    cups.append(edge[x])
                else:
                    f = edge[min(x, y)]
                    edge[x] = f
                    edge[y] = f
            edge[e] = fresh()
            seam.append((edge[e], edge[a], edge[b]))
        else:
            _, a, z, b, x, c, y = m
            edge[a], edge[b], edge[c] = fresh(), fresh(), fresh()
            links = [(edge[x], edge[y], edge[z]), (edge[a], edge[b], edge[y]),
                     (edge[b], edge[c], edge[z]), (edge[c], edge[a], edge[x])]
            tetra.append(links)
            seam.extend(links[1:])
    # Each tetrahedral link is a K4. Every facet still meets the final boundary.
    for link in tetra:
        check(len(set.union(*map(set, link))) == 6, 'tetrahedron has six facets')
        check(all(len(set(a) & set(b)) == 1 for a, b in combinations(link, 2)), 'bad link')
    check(set(disks) == set(edge.values()), 'two halves could color a hidden disk independently')
    check(len(seam) * 2 == len(vs) + 4*len(tetra), 'seam incidence')
    constraints = list(seam)
    for link in tetra:
        constraints.append(link[0])
    for t in vs:
        constraints.append(tuple(edge[e] for e in t))
    return disks, cups, constraints, len(tetra), len(seam), edge


def admissible(n, constraints):
    ne = [set() for _ in range(n)]
    for t in constraints:
        if len(set(t)) != 3:
            return
        for x in t:
            ne[x].update(set(t) - {x})
    c = [-1]*n
    def rec(todo):
        if not todo:
            yield tuple(c)
            return
        available = {i: {0, 1, 2} - {c[j] for j in ne[i]} for i in todo}
        f = min(todo, key=lambda i: (len(available[i]), -len(ne[i]), i))
        for k in sorted(available[f]):
            c[f] = k
            yield from rec(todo - {f})
        c[f] = -1
    yield from rec(set(range(n)))


PAIRS = tuple(combinations(range(3), 2))


def poly(term, powers):
    """One monomial times pair sums to the specified nonnegative powers."""
    p = {tuple(term)}
    def times(k):
        return {tuple(e+(i == k) for i, e in enumerate(m)) for m in p}
    for (a, b), k in zip(PAIRS, powers):
        check(k >= 0, 'must clear the denominator first')
        for _ in range(k):
            p = times(a) ^ times(b)
    return p


def rational(vs, cert):
    disks, cups, con, t, arcs, edge = cells(vs, cert.steps)
    states = list(admissible(len(disks), con))
    # Half cells: vertices on K and internal tetrahedra, boundary bicolored
    # arcs and internal seams, all disk facets of either chosen color.
    terms = []
    for c in states:
        exponent = [0]*3
        for i, f in enumerate(cups):
            exponent[c[f]] += cert.dots[i]
        denom = []
        for a, b in PAIRS:
            count = sum(x in (a, b) for x in c)
            rim = sum(c[e] in (a, b) for e in edge.values())
            check(rim == len(vs), 'bad bicolored boundary')
            half_chi = len(vs) + t - (arcs + rim) + count
            denom.append(half_chi)
        check(sum(denom) == sum(exponent), 'degree mismatch from independent cells')
        terms.append((exponent, denom))
    clear = [max([0]+[q[i] for _, q in terms]) for i in range(3)]
    denom = poly((0, 0, 0), clear)
    num = set()
    for e, powers in terms:
        num ^= poly(e, [a-b for a, b in zip(clear, powers)])
    check(num == denom and len(denom), 'closed evaluation is not the constant 1')
    return dict(disks=len(disks), cups=len(cups), tetrahedra=t, seams=arcs,
                admissible=len(states), half_eulers=sorted({tuple(q) for _, q in terms}),
                common_denominator_powers=clear, numerator_terms=len(num),
                polynomial_identity='numerator == denominator != 0 over F2[X,Y,Z]')


def audit(vs):
    cert, visited = find(vs)
    check(cert is not None, 'no certificate')
    info = verify(vs, cert)
    coeff = sum(all(row.count(i) == d for i, d in enumerate(info['target']))
                for row in product(*(indices(f) for f in info['factors'])))
    check(coeff % 2 == 1, 'coefficient must be odd')
    return dict(visited=visited, dots=cert.dots, choices=coeff, **rational(vs, cert))


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError('invalid certificate accepted')


if __name__ == '__main__':
    check(all(sorted(x) == sorted(y) for x, y in zip(DODECA, cases()['dodecahedron'].stars)),
          'wrong dodecahedron')
    check(sorted(map(len, faces(DODECA))) == [5]*12, 'not the intended embedding')
    results = {name: audit(vs) for name, vs in [('theta', THETA), ('tetrahedron', TETRA),
                                               ('dodecahedron', DODECA)]}
    cert, _ = find(DODECA)
    reject(verify, DODECA, Certificate(cert.steps, (0, 0, 0, 0)))
    reject(verify, DODECA, Certificate(cert.steps, (0, 1, 1, 1)))
    reject(rational, DODECA, Certificate(cert.steps, (0, 1, 1, 1)))
    reject(verify, DODECA, Certificate(cert.steps[1:], cert.dots))
    reject(verify, DODECA, Certificate(cert.steps[:-1], cert.dots))
    reject(faces, ((0, 1, 2), (0, 1, 2)))
    print(json.dumps(results, indent=2))
