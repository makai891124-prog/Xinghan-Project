"""Exact marked identity-return readings over F4, with no coloring input.

Input is a closed graph, via the list of its incident-edge triples. The three
names at a vertex need not come in a cyclic order. A parallel edge has its own
name. This module is pure Python 3.10+, with no graph or algebra dependencies.

The algorithms are exponential in the worst case. They neither call a planar
coloring routine nor supply the missing universal nonvanishing argument.
"""
from __future__ import annotations
from collections import Counter
from itertools import combinations
from typing import Iterable, Sequence

Vec = tuple[int, ...]
Star = tuple[int, int, int]


def from_pairs(edges: Sequence[tuple[int, int]]) -> list[Star]:
    nodes: dict[int, list[int]] = {}
    for i, (x, y) in enumerate(edges):
        nodes.setdefault(x, []).append(i)
        nodes.setdefault(y, []).append(i)
    if not all(len(row) == 3 for row in nodes.values()):
        raise ValueError("need three edge ends at every vertex")
    return [tuple(nodes[i]) for i in sorted(nodes)]


def combine(x: Vec, y: Vec, k: int = 1) -> Vec:
    if len(x) != len(y):
        raise ValueError("dimension mismatch")
    return tuple((a+k*b) % 3 for a, b in zip(x, y))


def norm(v: Vec, k: int) -> Vec:
    return tuple(k*a % 3 for a in v)


def unit(n: int, i: int) -> Vec:
    return tuple(int(i == j) for j in range(n))


class Basis:
    """Represent a covector by the ORIGINAL independent rows modulo three."""
    def __init__(self, width: int):
        self.width = width
        self.pivots: dict[int, tuple[Vec, Vec]] = {}
        self.items: list[int] = []

    def reduce(self, row: Vec) -> tuple[Vec, Vec]:
        coeff = (0,)*self.width
        for j, (b, c) in self.pivots.items():
            if row[j]:
                k = row[j]
                row = combine(row, b, -k)
                coeff = combine(coeff, c, k)
        return row, coeff

    def add(self, row: Vec, index: int):
        rest, coeff = self.reduce(row)
        if any(rest):
            j = next(i for i, x in enumerate(rest) if x)
            x = rest[j]                           # 1 and 2 are self-inverse
            label = combine(unit(self.width, len(self.items)), coeff, -1)
            self.pivots[j] = norm(rest, x), norm(label, x)
            self.items.append(index)

    def project(self, row: Vec) -> Vec | None:
        rest, v = self.reduce(row)
        return None if any(rest) else v[:len(self.items)]


def kernel(rows: list[Vec], n: int) -> list[Vec]:
    """A basis of all phase assignments satisfying the vertex sum equations."""
    a = list(rows)
    used: list[int] = []
    for col in range(n):
        t = len(used)
        pick = next((i for i in range(t, len(a)) if a[i][col]), None)
        if pick is None:
            continue
        a[t], a[pick] = a[pick], a[t]
        a[t] = norm(a[t], a[t][col])
        for i in range(len(a)):
            if i != t and a[i][col]:
                a[i] = combine(a[i], a[t], -a[i][col])
        used.append(col)
    out = []
    for j in range(n):
        if j not in used:
            x = list(unit(n, j))
            for i, col in enumerate(used):
                x[col] = -a[i][j] % 3
            out.append(tuple(x))
    return out


# A Boolean polynomial is a parity set of monomial masks. x*x=x, 1+1=0.
Poly = set[int]


def mul(p: Poly, q: Poly) -> Poly:
    out: Poly = set()
    for x in p:
        for y in q:
            t = x | y
            if t in out:
                out.remove(t)
            else:
                out.add(t)
    return out


def nonzero_turn(v: Vec) -> Poly:
    """Boolean condition sum v[i]*s[i] != 0, s[0]=1, s[i]=(-1)^x[i-1]."""
    residue: list[Poly] = [set(), set(), set()]
    residue[v[0]] = {0}
    for i, k in enumerate(v[1:]):
        if k:
            # x_i=0 adds k, x_i=1 subtracts k. Lift the two branches in ANF.
            prev = residue
            residue = [prev[(r-k) % 3] ^ mul({1 << i}, prev[(r-k) % 3] ^ prev[(r+k) % 3])
                       for r in range(3)]
    return residue[1] ^ residue[2]


def advance(s: set[Vec], v: Vec) -> set[Vec]:
    """The two translated supports are XORed, not unioned."""
    return {combine(d, v) for d in s} ^ {combine(d, v, -1) for d in s}


class Return:
    def __init__(self, stars: Iterable[Star], *, circles: int = 0):
        self.stars = [tuple(t) for t in stars]
        if not all(len(t) == 3 for t in self.stars):
            raise ValueError("star must have three edge ends")
        count = Counter(e for t in self.stars for e in t)
        if (any(type(e) is not int for e in count)
                or set(count) != set(range(len(count))) or any(k != 2 for k in count.values())):
            raise ValueError("edge names must be 0,...,m-1, used twice each")
        if type(circles) is not int or circles < 0:
            raise ValueError("invalid number of vertex-free circles")
        self.n = len(count)+circles
        self.circles = circles
        rows = [tuple(t.count(j) % 3 for j in range(self.n)) for t in self.stars]
        self.K = kernel(rows, self.n)
        self.basis = Basis(len(self.K))
        turns = []
        for i, (x, y, _) in enumerate(self.stars):
            turn = tuple((k[x]-k[y]) % 3 for k in self.K)
            self.basis.add(turn, i)
            turns.append(turn)
        self.h = len(self.basis.items)
        self.turns: list[Vec] = []
        for t in turns:
            w = self.basis.project(t)
            assert w is not None
            self.turns.append(w)
        self._support: set[Vec] | None = None
        self.period: dict | None = None
        self.sizes: list[int] = []

    def coordinates(self, d: Sequence[int]) -> Vec | None:
        if len(d) != self.n or any(type(i) is not int or i < 0 for i in d):
            raise ValueError("need a non-negative integer dot count per edge")
        return self.basis.project(tuple(sum(a*b for a, b in zip(k, d)) % 3 for k in self.K))

    def support(self) -> set[Vec]:
        """Sparse group algebra. Basis turns first, then dependent ones, one per star."""
        if self._support is not None:
            return self._support
        s = {(0,)*self.h}
        self.sizes = [len(s)]
        order = self.basis.items + [i for i in range(len(self.stars)) if i not in self.basis.items]
        for i in order:
            v = self.turns[i]
            t = advance(s, v)
            self.sizes.append(len(t))
            if not t:
                assert s and {combine(x, v) for x in s} == s
                self.period = dict(star=i, direction=list(v), before=len(s),
                                   distinct_per_orbit=3 if any(v) else 1)
                s = t
                break
            s = t
        self._support = s
        return s

    def read(self, d: Sequence[int]) -> int:
        v = self.coordinates(d)
        return int(v is not None and norm(v, -1) in self.support())

    def polynomial(self) -> Poly:
        """No Tait state or orbit is generated. Terms are monomials, not states."""
        if self.h == 0:
            return set() if self.stars else {0}
        p = {0}
        for i, v in enumerate(self.turns):
            if i not in self.basis.items:
                p = mul(p, nonzero_turn(v))
                if not p:
                    break
        return p

    def mark(self) -> Vec | None:
        """One maximum-degree monomial gives a physical mark. No support search."""
        p = self.polynomial()
        if not p:
            return None
        top = max(p, key=lambda x: (x.bit_count(), -x))
        result = [0]*self.n
        for j, i in enumerate(self.basis.items):
            if j == 0 or not (top >> (j-1) & 1):
                x, y, _ = self.stars[i]
                result[x] += 1
                result[y] -= 1
        return tuple(x % 3 for x in result)

    def lightest_binary(self) -> Vec | None:
        """Optional exact minimum within the 0/1 dots. Independent of mark()."""
        if not self.support():
            return None
        for size in range(0, self.n+1, 3):
            for subset in combinations(range(self.n), size):
                d = tuple(int(k in subset) for k in range(self.n))
                if self.read(d):
                    return d
        return None

    def record(self, include_binary=True) -> dict:
        p = self.polynomial()
        d = self.mark()
        s = self.support()
        assert bool(p) == bool(s)
        degree = max((m.bit_count() for m in p), default=None)
        order = min((sum(bool(i) for i in v) for v in s), default=None)
        if d is not None:
            assert self.read(d) == 1
            assert order == self.h-degree
        out = dict(vertices=len(self.stars), edges=self.n, free_circles=self.circles,
                   stars=self.stars, phase_dimension=len(self.K), turn_rank=self.h,
                   independent_vertices=self.basis.items, terms=len(p), degree=degree,
                   minimum_basis_turns=order, mark=d, sparse_support=len(s),
                   successive_sizes=self.sizes, first_period=self.period)
        if include_binary:
            out["lightest_binary"] = self.lightest_binary()
        return out
