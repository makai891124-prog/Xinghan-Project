"""Rigorous lower bounds for extra Selberg mass in r21audit.md.

Integer price unit 10^-6, integration cells of width 250 such units.
Every coarse certificate can be split into unit cells for Maynard.
No files, network or nonstandard packages are needed.
"""

from collections import defaultdict
from itertools import combinations

P = 10**12
H = 250


def ceil(x, y):
    return (x+y-1)//y


def cells(a,b):
    return range(a,b-H+1,H)


def mass(i):
    j = i+H
    # Midpoint and trapezoid bounds for the integral of 1/x.
    return 2*(j-i)*P//(i+j), ceil((j-i)*(i+j)*P, 2*i*j)


def layer(b):
    d = 2*b-500000+10
    assert 0 < d < 1000 and 2*b+2+4 < 500000+d
    # Each edge lists lower endpoints of distinct, disjoint prime bands.
    vertices = set()
    edges = []
    def insert(q):
        u, v = sum(q), sum(q)+len(q)*H
        if not (40*d+10<=u and v<=50000-7*d-10):
            return
        lo = 100000+12*d-u+10
        hi = 100000-4*d-ceil(3*v,5)-10
        for r in cells(ceil(lo,H)*H, hi):
            assert r>50000
            assert v+1 < 50000-7*d and u > 40*d
            assert u+r > 100000+12*d
            assert 5*(r+H+1)+3*(v+1) < 5*(100000-4*d)
            assert v+r+H < b-10
            edge = q+(r,)
            assert tuple(sorted(set(edge))) == edge
            vertices.update(edge)
            edges.append(edge)

    for q in cells(ceil(40*d+10,H)*H, 50000-7*d-10):
        insert((q,))
    npairs = len(edges)
    for p,q in combinations(cells(1000+H, 40*d),2):
        insert((p,q))
    assert len(edges)==len(set(edges))
    assert all(i>1000 and i%H==0 for i in vertices)
    mass_table = {i:mass(i) for i in vertices}
    margins = [defaultdict(int),defaultdict(int)]
    records = []
    for e in edges:
        k = len(e)
        s = P**(3-k)
        lo, hi = s, s
        for i in e:
            lb,ub = mass_table[i]
            lo *= lb
            hi *= ub
        parts = []
        for a in range(k+1):
            for S in combinations(e,a):
                rem = hi
                for i in S:
                    rem = (rem//mass_table[i][1])*P
                margins[k-2][S] += rem
                parts.append(S)
        records.append((k,lo,parts))

    pure = total = 0
    for k,lo,parts in records:
        m,n = [sum(M[S] for S in parts) for M in margins]
        if k==2:
            pure += (P*lo)//m
        total += (P*lo)//(m+n)
    return npairs,len(edges)-npairs,pure,total


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    sums = [0,0,0]
    early = [0,0,0]
    print('b, delta, #pairs, #triples, prime_only, combined')
    for b in range(250010,250491,10):
        p,q,x,y = layer(b)
        print(b,2*b-500000+10,p,q,x,y)
        dest = early if b<=250200 else sums
        dest[0]+=x
        dest[1]+=y
        dest[2]+=max(x,y)
    print('gains up to .2502 /',10**5*P,':',early)
    print('gains beyond .2502 /',10**5*P,':',sums)
    print('all gains /',10**5*P,':',[x+y for x,y in zip(early,sums)])
    assert early[:2] == [1624405236415,1653789047509]
    assert sums[:2] == [504152159851,658857303579]
    # Upper bounds for feasible total energy and the empty-label count,
    # and a lower bound for active energy on compatible lower layers.
    scale = 10**5*P
    a = scale//4
    t = 2502*scale//10000
    assert 10**6*scale < 3999736*(a+early[1])
    assert 10**6*scale < 3999631*(a+early[1]+sums[1])
    assert 10**6*scale*sums[1] > 105*t*(t+sums[1])
