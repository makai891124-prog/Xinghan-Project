"""Degree-zero disk markings with exactly two single dots.

Only the list of linear factors and the set of empty disks are given.
Masks for rows use disk positions. Masks for cofactors use row positions.
A wide disk is allowed. The cost can still be exponential in empty disks.
"""
from __future__ import annotations
from itertools import combinations
from functools import reduce
from operator import xor

from foam import check, indices
from pivot import validate


def parities(rows, empty):
    """Remaining row masks, after assigning two distinct rows per empty disk.

    An allocation is a choice of an unordered pair of *positions* for each
    disk. Remove the two positions, and toggle the new mask modulo two.
    """
    edges = {x: sum(1<<i for i,row in enumerate(rows) if (row>>x)&1) for x in empty}
    alive = {(1<<len(rows))-1}
    for x in sorted(empty,key=lambda i: edges[i].bit_count()):
        seen = set()
        for m in alive:
            for a,b in combinations(indices(m & edges[x]),2):
                z = m ^ (1<<a) ^ (1<<b)
                if z in seen:
                    seen.remove(z)
                else:
                    seen.add(z)
        alive = seen
        if not alive:
            break
    return alive


def join(pairs,n):
    """XOR rank-at-most-two alternating tables. Return n bit rows."""
    out = [0]*n
    for u,v in pairs:
        for a in indices(u):
            out[a] ^= v
        for b in indices(v):
            out[b] ^= u
    return tuple(out)


def shortest(table,order=None):
    """Exactly minimize the number of summands u v^T + v u^T."""
    n = len(table)
    validate(n,table)
    order = tuple(range(n)) if order is None else tuple(order)
    check(sorted(order)==list(range(n)), 'need a permutation of the slots')
    for i,row in enumerate(table):
        check(not (row>>i)&1 and all((table[j]>>i)&1 for j in indices(row)),
              'expected a symmetric table with zero diagonal')
    w = list(table)
    layers = []
    for a in order:
        if w[a]:
            b = next(j for j in order if w[a]>>j & 1)
            u,v = w[a],w[b]
            layers.append((u,v))
            for i in indices(u):
                w[i] ^= v
            for j in indices(v):
                w[j] ^= u
    check(not any(w),'residual after last pair')
    return tuple(layers)


def response(n,rows,empty):
    """Compute all pair readings, an optimal decomposition and a witness, if any."""
    rows = tuple(rows)
    validate(n,rows)
    t = tuple(empty)
    check(len(t)==len(set(t)) and all(type(i) is int and 0<=i<n for i in t),
          'bad blank positions')
    k = len(t)
    m = len(rows)
    check(m==2*k+2,'need exactly two singles')
    check(n>=k+2,'fewer than two positive slots')
    active = ((1<<n)-1) ^ sum(1<<i for i in t)
    masks = parities(rows,t)
    # The intermediate form acts on row positions. Pull each summand
    # back to the original disk coordinates, then minimize a second time.
    def terms():
        for z in masks:
            a,b = indices(z)
            yield (1<<a,1<<b)
    cofactors = shortest(join(terms(),m))
    def lift(v):
        return reduce(xor,(rows[i] for i in indices(v)),0) & active
    table = join(((lift(u),lift(v)) for u,v in cofactors),n)
    layers = shortest(table)
    dots = None
    for i,z in enumerate(table):
        if z:
            j = next(indices(z))
            dots = tuple(1 if x in (i,j) else 2*((active>>x)&1) for x in range(n))
            break
    return dict(table=table,layers=layers,cofactor_layers=len(cofactors),
                remaining=len(masks),dots=dots)


def predict(table,a,b):
    """The one-pair hypothesis. Its validity needs a proof or an independent test."""
    check(0<=a<len(table) and 0<=b<len(table) and table[a]>>b&1,'need a lit pair')
    return join([(table[a],table[b])],len(table))
