"""Independent small-case checks for three finite theorems. Python 3.10+."""
from itertools import product
from collections import deque
from fractions import Fraction

def check_pattern():
    checked = 0
    for mask in range(1, 256, 2):
        P = [i for i in range(1, 8) if (mask >> i) & 1]
        k = (len(P)+1).bit_length()-1
        cols = [j for j in range(1, 8) if j.bit_count() <= k]
        pivots = {}
        for row in P:
            v = [Fraction((row&j)==j) for j in cols]
            for i, x in enumerate(v):
                if not x: continue
                if i not in pivots:
                    pivots[i] = [y/x for y in v]
                    break
                v[:] = [y-x*z for y,z in zip(v,pivots[i])]
        assert len(pivots) == len(P)
        checked += 1
    return checked

def check_cut():
    checked = 0
    for u in product(range(3),repeat=4):
        candidates = list(product(*(range(m+1) for m in u)))
        for b in product(range(4), repeat=2):
            actual = {(x+y,z+w) for x,y,z,w in candidates if x+z<=b[0] and y+w<=b[1]}
            rhs = [sum(min(b[j],sum(u[2*i+j] for i in range(2) if s>>i&1)) for j in range(2)) for s in (1,2,3)]
            for g in product(range(5), repeat=2):
                cut = g[0]<=rhs[0] and g[1]<=rhs[1] and sum(g)<=rhs[2]
                assert cut == (g in actual)
                checked += 1
    return checked

def check_residues():
    checked = 0
    for q in range(1,10):
        for M in range(5):
            P = {(0,0):0}
            Q = deque(P)
            def step(v,j):
                return ((v[0]+j)%q,(v[1]+j*j)%q)
            while Q:
                v = Q.popleft()
                for j in range(1,M+1):
                    w = step(v,j)
                    if w not in P:
                        P[w]=P[v]+1
                        Q.append(w)
            for v in product(range(q),repeat=2):
                for j in range(1,M+1):
                    assert P.get(step(v,j),q*q) <= P.get(v,q*q)+1
            for n in range(6):
                for f in product(range(M+1),repeat=n):
                    v = sum(f)%q,sum(j*j for j in f)%q
                    assert P[v] < q*q and P[v] <= sum(j>0 for j in f)
                    checked += 1
    return checked


def check_pinning():
    from itertools import permutations, combinations
    edges = list(combinations(range(4),2))
    for mask in range(64):
        E = [e for i,e in enumerate(edges) if mask >> i & 1]
        # Clamping any value above 2 to 2 preserves the anchor and cannot increase the energy.
        fvals = [(2,)+x for x in product(range(3), repeat=3)]
        def energy(f):
            return sum((f[i]-f[j])**2 for i,j in E)
        F = {s:min(energy(f) for f in fvals if all(f[i+1]==0 for i in range(3) if s>>i&1))
             for s in range(8)}
        for s,t in product(range(8),repeat=2):
            assert F[s&t]+F[s|t] <= F[s]+F[t]
            assert F[s] <= F[s|t]
        for order in permutations(range(3)):
            marginal = {}
            v=0
            for i in order:
                marginal[i]=F[v|1<<i]-F[v]
                v |= 1<<i
            for s in range(8):
                assert sum(marginal[i] for i in order if s>>i&1) <= F[s]-F[0]
    return 64

if __name__ == "__main__":
    for test in (check_pattern,check_cut,check_residues,check_pinning):
        print(test.__name__,test())
