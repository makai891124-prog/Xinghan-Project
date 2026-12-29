"""Hankel -> multiply by a fixed inverse Gram matrix -> fuse support.

Rows and columns use the same retained list. Entries are integers 0..3
encoding GF(4). Only exact arithmetic. No numerical rank tolerance.
"""
from __future__ import annotations
import json
from random import Random
from seam import MUL, INV, charge, digits, keep, mark, require, restore, retained, size, transform, words
from polygon import starts


def unit(n):
    return [[int(i == j) for i in range(n)] for j in range(n)]


def transpose(x):
    return [list(row) for row in zip(*x,strict=True)]


def axpy(a, k, b):
    """The sum of a and k*b in GF(4)."""
    row = MUL[k]
    return [x ^ row[y] for x,y in zip(a,b,strict=True)]


def add(a, b):
    return [axpy(row,1,t) for row,t in zip(a,b,strict=True)]


def times(a, b):
    result = []
    for row in a:
        require(len(row)==len(b), 'inner dimension')
        z = [0] * (len(b[0]) if b else 0)
        for k,t in zip(row,b):
            if k:
                z = axpy(z,k,t)
        result.append(z)
    return result


def eliminate(matrix, inverse=False):
    n = len(matrix)
    require(all(len(row) == n for row in matrix), 'square matrix required')
    a = [list(row) for row in matrix]
    if inverse:
        a = [z+r for z,r in zip(a,unit(n))]
    piv = 0
    for j in range(n):
        i = next((i for i in range(piv,n) if a[i][j]),None)
        if i is None:
            continue
        a[piv],a[i] = a[i],a[piv]
        row = MUL[INV[a[piv][j]]]
        a[piv] = [row[t] for t in a[piv]]
        for k in range(0 if inverse else piv+1,n):
            if k!=piv and a[k][j]:
                a[k] = axpy(a[k],a[k][j],a[piv])
        piv += 1
    if not inverse:
        return piv
    require(piv==n and [r[:n] for r in a]==unit(n), 'singular matrix')
    return [r[n:] for r in a]


def diag_conjugate(J, Ji, vals):
    return times([[MUL[x][y] for x,y in zip(r,vals,strict=True)] for r in J],Ji)


class Interface:
    def __init__(self,n):
        require(0 <= n <= 6, 'dense demonstration is limited to six ports')
        self.n = n
        self.words = list(words(n))
        self.rows = [d for d in digits(n) if keep(d)]
        self.valid = [x for x in self.words if not charge(x)]
        self.dim = size(n)
        self.eyes = unit(self.dim)
        self.J = [[mark(d,x) for x in self.valid] for d in self.rows]
        self.Ji = eliminate(self.J,True)
        require(times(self.J,self.Ji)==self.eyes, 'inverse transform')
        self.C = times(transpose(self.Ji),self.Ji)
        self.gram = times(self.J,transpose(self.J))
        require(times(self.gram,self.C)==self.eyes, 'correction')
        index = {d:i for i,d in enumerate(digits(n))}
        self.lookup = [[index[tuple((a+b)%3 for a,b in zip(d,e))]
                        for e in self.rows] for d in self.rows]

    def hankel(self, rec):
        """Use only the retained readings of a balanced table."""
        m = transform(restore(rec,self.n),self.n)
        return [[m[i] for i in row] for row in self.lookup]

    def action(self, rec):
        return times(self.hankel(rec), self.C)

    def scan(self, records):
        total = [[0]*self.dim for _ in range(self.dim)]
        for rec in records:
            p = self.action(rec)
            guard = times(times(p,p),p)
            total = add(guard,times(add(self.eyes,guard),total))
        return total

    def read(self, f):
        return retained([f(x) if not charge(x) else 0 for x in self.words],self.n)


def five():
    q = Interface(5)
    occ = lambda x: int(bool(starts(x)))
    cross = lambda x: occ(tuple(x[(2*i)%5] for i in range(5)))
    a,b = q.read(occ),q.read(cross)
    H,G = q.hankel(a),q.hankel(b)
    A,B = q.action(a),q.action(b)
    require(add(H,G)==q.gram and add(A,B)==q.eyes, 'complement')
    require(times(A,A)==A and times(B,B)==B, 'idempotence')
    stop = times(A,B)
    require(stop==times(B,A) and not any(map(any,stop)), 'incompatible')
    require(q.scan([a,a])==A and q.scan([a,b])==q.eyes, 'control fusion')
    raw = eliminate(times(H,G))
    require(raw>0, 'negative control failed')
    return dict(states=3**q.n, channels=q.dim, left=eliminate(H), right=eliminate(G),
                parallel=eliminate(times(A,A)), star=eliminate(stop),
                uncorrected_product=raw, union=eliminate(q.scan([a,b])))


def test(large=False):
    rng = Random(7264)
    checks = 0
    for n in range(0,6 if large else 5):
        q = Interface(n)
        for _ in range(4):
            f,g = [{x:rng.randrange(4) for x in q.valid} for _ in range(2)]
            a,b = q.read(f.get),q.read(g.get)
            h,k = q.hankel(a), q.hankel(b)
            require(eliminate(h)==sum(v!=0 for v in f.values()),'retained scalar rank')
            A,B = q.action(a),q.action(b)
            require(A==diag_conjugate(q.J,q.Ji,list(f.values())), 'all coordinates')
            both = times(A,B)
            require(both==times(B,A), 'commutation')
            require(times(A,k)==q.hankel(q.read(lambda x: MUL[f[x]][g[x]])), 'product')
            require(eliminate(both)==sum(bool(f[x] and g[x]) for x in q.valid), 'joint rank')
            flags = q.scan([a,b,a])
            require(flags==q.scan([b,a]), 'all repeated observations')
            require(eliminate(flags)==sum(bool(f[x] or g[x]) for x in q.valid), 'union rank')
            checks += 1
    return dict(five=five(),random_pairs=checks)


if __name__ == '__main__':
    print(json.dumps(test(True),indent=2))
