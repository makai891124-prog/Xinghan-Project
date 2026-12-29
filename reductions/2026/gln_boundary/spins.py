"""Compute integral projector ranks using binary row reduction.

The small method translates an m-edge bit vector by all six local kicks.
An optional comparison compresses using Xinghan's ternary return coordinates.
No colour is prescribed. Exact natural counts are an independent check.
"""
from __future__ import annotations
from collections import deque
from itertools import permutations
from pathlib import Path
import json
import sys

from currents import tetrahedron
from polygon import circle
from pulses import counts, ordered, web
from seam import require
from strips import Diagram, seal


def rank_orbit(z, n):
    """Span of the translations of z in F2[(Z/3)^n].

    Close the span under positive coordinate shifts. Expand newly
    independent rows only. The transpose convention is immaterial here.
    """
    size = 3**n
    require(0 <= z < (1<<size), 'incorrect width')
    masks = []
    s = 1
    while s < size:
        base = (1<<s)-1
        block = 3*s
        while block < size:
            base |= (base<<block) | (base<<(2*block))
            block *= 3
        masks.append((s,base,base | (base<<s)))
        s *= 3
    pivots, todo = {}, deque()
    def append(w):
        while w:
            i = w.bit_length()-1
            if i not in pivots:
                todo.append(w)
                pivots[i] = w
                break
            w ^= pivots[i]
    append(z)
    while todo:
        a = todo.popleft()
        for s,low,first_two in masks:
            append(((a & first_two)<<s) | ((a>>(2*s)) & low))
    return len(pivots)


def to_bits(rows,n):
    bits = bytearray((3**n+7)//8)
    for word in rows:
        k = 0
        for x in reversed(word):
            k = 3*k+x
        bits[k>>3] ^= 1<<(k&7)
    return int.from_bytes(bits,'little')


def kicks(stars, m):
    """Row at zero in the product in SeamSpin.lean."""
    r = {(0,)*m}
    for tri in stars:
        new = set()
        for x in r:
            for q in permutations((0,1,2)):
                z = list(x)
                for i,b in zip(tri,q,strict=True):
                    z[i] = (z[i]+b)%3
                new.symmetric_difference_update((tuple(z),))
        r = new
    return r


def compressed(g, probe):
    r = probe.Return(g.stars)
    q = len(r.K)
    require(q>=r.h and 0<=r.h<=13, 'small comparison only')
    bits = to_bits(r.support(),r.h)
    rank = rank_orbit(bits,r.h)
    return dict(width=q, active=r.h, support=bits.bit_count(), rank=rank,
                restored=rank*3**(q-r.h))


def general(n,k=1):
    """Generalized Petersen G(n,k), with simple inner cycle when gcd(n,k)=1."""
    stars = [(i,(i+1)%n,n+i) for i in range(n)]
    stars += [(2*n+i,2*n+(i+k)%n,n+i) for i in range(n)]
    return Diagram(stars,(),(0,)*(3*n))


def sample(large):
    theta = Diagram([(0,1,2),(0,2,1)],(),(0,)*3)
    blocked = Diagram([(0,1,2),(0,3,4),(1,3,4),(2,5,6),(5,7,8),(6,7,8)],(),(0,)*9)
    graphs = dict(theta=theta, tetra=tetrahedron(), bridge=blocked, prism=general(3),
                  cube=seal(circle(4),circle(4),(0,)*4), petersen=general(5,2),
                  dodecahedron=general(10,2))
    if large:
        graphs['pulse'] = ordered(web())
    return graphs


def test(large=False,prior=False):
    expected = dict(theta=6,tetra=6,bridge=0,prism=6,cube=24,petersen=0,
                    dodecahedron=60,pulse=144)
    if prior:
        here = Path(__file__).resolve().parent
        roots = [here.parents[2]/'four-color'/'marked',here.parents[2]/'marked',here.parent/'marked']
        prev = next((r for r in roots if (r/'probe.py').is_file()),None)
        require(prev is not None,'expected sibling four-color/marked/probe.py')
        sys.path.insert(0,str(prev))
        try:
            import probe
            require(Path(probe.__file__).resolve()==(prev/'probe.py').resolve(),'wrong probe')
        finally:
            sys.path.pop(0)
    out = {}
    for name,g in sample(large).items():
        n = len(g.dots)
        true_n = counts(g).get((),0)
        require(true_n==expected[name],name)
        z = dict(natural=true_n)
        if n<=9:
            row = kicks(g.stars,n)
            require(kicks(g.stars[::-1]+g.stars[:1],n)==row,'repeated row')
            z['full_rank'] = rank_orbit(to_bits(row,n),n)
            require(z['full_rank']==true_n,'full rank')
        if prior:
            z.update(compressed(g,probe))
            require(z['restored']==true_n,'quotient rank')
        out[name] = z
    return out


if __name__=='__main__':
    print(json.dumps(test('--full' in sys.argv,'--legacy' in sys.argv),indent=2))
