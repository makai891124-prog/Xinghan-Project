"""Deterministic oriented triangular spheres and their cubic duals. No colors."""
from collections import defaultdict
from random import Random
from foam import check, faces


def boundary(t):
    x,y,z = t
    return ((x,y),(y,z),(z,x))


def oriented(ts):
    arcs = {(a,b):i for i,t in enumerate(ts) for a,b in boundary(t)}
    verts = {x for t in ts for x in t}
    check(len(arcs) == 3*len(ts) and all((b,a) in arcs for a,b in arcs),'orientation')
    check(len(verts)+len(ts)-len(arcs)//2 == 2,'sphere Euler count')
    return arcs


def belts(n, k):
    """Two poles and k latitude rings of length n. There are 2 n k dual vertices."""
    check(n >= 3 and k >= 1, 'ring sizes')
    def v(i, j):
        return n*i + j%n
    top, bot = n*k, n*k+1
    cap1 = [(top, v(0,j), v(0,j+1)) for j in range(n)]
    cap2 = [(bot,v(k-1,j+1),v(k-1,j)) for j in range(n)]
    rows = []
    for i in range(k-1):
        for j in range(n):
            a,b,c,d = v(i,j), v(i,j+1), v(i+1,j), v(i+1,j+1)
            rows.extend([(b,a,c),(c,d,b)])
    return tuple(cap1 + rows + cap2)


def dual(ts):
    arcs = oriented(ts)
    edges = {e:i for i,e in enumerate(sorted(e for e in arcs if e[0] < e[1]))}
    vs = tuple(tuple(edges[min(a,b),max(a,b)] for a,b in boundary(t)) for t in ts)
    faces(vs)
    return vs


def truncate(ts):
    """Truncate the vertices of the primal triangulation (icosahedron -> football)."""
    arcs = oriented(ts)
    next_at = {(x,y):t[(i+2)%3] for t in ts for i,(x,y) in enumerate(boundary(t))}
    prev_at = {(x,z):y for (x,y),z in next_at.items()}
    edge = {e:i for i,e in enumerate(sorted(e for e in arcs if e[0]<e[1]))}
    sides = {e:i+len(edge) for i,e in enumerate(sorted(arcs))}
    vs = tuple((edge[min(x,y),max(x,y)],sides[x,y],sides[x,prev_at[x,y]]) for x,y in sorted(arcs))
    faces(vs)
    return vs


def subdivide(ts):
    """All triangle sides bisected, each original face divided into four."""
    arcs = oriented(ts)
    start = max(x for x,_ in arcs)+1
    mid = {e:i+start for i,e in enumerate(sorted(e for e in arcs if e[0]<e[1]))}
    out = []
    for t in ts:
        x,y,z = t
        a,b,c = (mid[min(u,v),max(u,v)] for u,v in boundary(t))
        out.extend([(x,a,c),(y,b,a),(z,c,b),(a,b,c)])
    return tuple(out)


def flipped(ts, changes, seed, floor=3):
    """Perform legal diagonal exchanges with a floor on the affected degrees."""
    rng, ts = Random(seed),list(ts)
    for _ in range(changes):
        arcs = oriented(ts)
        degrees = defaultdict(int)
        for x,y in arcs:
            degrees[x]+=1
        choices=list(arcs)
        rng.shuffle(choices)
        for a,b in choices:
            if min(degrees[a],degrees[b]) <= floor:
                continue
            i,j = arcs[a,b],arcs[b,a]
            c,d = (set(ts[i])-{a,b}).pop(), (set(ts[j])-{a,b}).pop()
            if c == d or (c,d) in arcs:
                continue
            ts[i],ts[j]=(c,d,b),(d,c,a)
            break
        else:
            break
    oriented(ts)
    return tuple(ts)


def relabel(vs, seed, reverse=False):
    rng = Random(seed)
    names = sorted({i for v in vs for i in v})
    order = rng.sample(names, len(names))
    mapping = dict(zip(names, order))
    result=[]
    for t in vs:
        u=tuple(mapping[i] for i in (t[::-1] if reverse else t))
        j=rng.randrange(3)
        result.append(u[j:]+u[:j])
    rng.shuffle(result)
    faces(result)
    return tuple(result)
