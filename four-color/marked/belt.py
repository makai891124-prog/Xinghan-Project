"""Four non-adaptive probes on a belt with k >= 1 four-vertex rings.

The first differing bit selects the movie before any color calculation.
With just k,z,x,y this only uses local indices. --film emits all moves.
Number the four sectors clockwise from 0. Ring 0 is the north ring in
the Python input. Lean's t counts from the south, t = k-1-ring.
"""
from __future__ import annotations
from collections import defaultdict
import argparse
import json

from foam import adjacent, check, faces, indices
from spheres import belts, boundary, dual



def index(k):
    return {e:i for i,e in enumerate(sorted(e for t in belts(4,k)
                                           for e in boundary(t) if e[0] < e[1]))}


def high(q):
    return int(q%4 < 2)


def title(k, v):
    """The four-bit potential *of a face*, packed least significant lamp first."""
    check(k >= 1 and 0 <= v < 4*k+2, "unknown face")
    if v == 4*k:
        return 7*(k%2)
    if v == 4*k+1:
        return 8+(1-high(k))
    q,j = divmod(v,4)
    low = (7*((k-1-q)%2)) ^ (1<<j if j<3 else 0)
    return 8*(high(q+1)^(j%2)) ^ low


def meets(k, u, v):
    if u > v:
        return meets(k,v,u)
    if not (k >= 1 and 0 <= u < v < 4*k+2 and u < 4*k):
        return False
    a,i = divmod(u,4)
    if v == 4*k:
        return a == 0
    if v == 4*k+1:
        return a == k-1
    b,j = divmod(v,4)
    return (a == b and (i-j)%2 == 1) or (a+1 == b and (i-j)%4 in (0,1))


def setting(k, b):
    """Rotation of the original cube, and its three premarked edge names."""
    check(k >= 1 and b in range(4), "unknown lamp")
    if b == 0:
        return 0, ([0,3,4] if high(k) else [0,4,4])
    if b == 1:
        return 1, [0,3,4]
    if b == 2:
        return 0, [0,0,3]
    return 1-high(k), [0,4,6]


def side(k, b, layer):
    """Parity of the two selected north spokes, peeling from north to south."""
    check(0 <= layer < k-1, "no next ring")
    return b%2 if b < 3 else 1-high(layer+1)


def base_corner(k, shift, i):
    return 4*(k-1)+(i+shift)%4 if i < 4 else 4*k+i-4


def choose(k, z, x, y):
    """At the face z join the two edges facing x and y."""
    check(k >= 1 and x != y and meets(k,z,x) and meets(k,z,y),
          "need two different edges on the same face")
    first,second = title(k,z)^title(k,x), title(k,z)^title(k,y)
    check(first != second, "addresses collided")
    b = next(indices(first^second))
    rotation,dots = setting(k,b)
    pairs = list(index(1))
    old = [sorted(base_corner(k,rotation,i) for i in pairs[e]) for e in dots]
    return dict(k=k, face=z, other_faces=[x,y], words=[first,second], lamp=b,
                seed_rotation=rotation, cube_dots=dots, dots_as_face_pairs=old,
                spoke_period=[side(k,b,q) for q in range(min(k-1,4))],
                layers=k-1, vertices_after=8*k+2, zips_after=2*k+3,
                disks=k+3, dots_after=3)


class Cut:
    """Mutable incidence maps. Apply only the prescribed move, never a move search."""
    def __init__(self, g):
        self.stars = {}
        self.ends = defaultdict(set)
        self.next = len(g)
        self.film = []
        for i,t in enumerate(g):
            self.add(i,t)
        check(all(len(t)==2 for t in self.ends.values()), "open wire")

    def add(self, i, t):
        check(i not in self.stars and len(set(t))==3, "loop or repeated star")
        self.stars[i] = t
        for e in t:
            self.ends[e].add(i)

    def drop(self, i):
        t = self.stars.pop(i)
        for e in t:
            self.ends[e].remove(i)
        return t

    def zip(self, e):
        j,i = sorted(self.ends[e])
        a,b = adjacent(self.drop(i),e)
        c,d = adjacent(self.drop(j),e)
        check(a != c and b != d, "wrong zip")
        relabel = {a:min(a,d), d:min(a,d), b:min(b,c), c:min(b,c)}
        touched = set().union(*(self.ends[f] for f in relabel))
        for v in sorted(touched):
            self.add(v,tuple(relabel.get(f,f) for f in self.drop(v)))
        self.film.append(("zip",e,a,d,b,c))
        return relabel

    def triangle(self, group):
        i,j,k = sorted(set().union(*(self.ends[e] for e in group)))
        v,u,w = self.drop(i),self.drop(j),self.drop(k)
        (a,),(b,),(c,) = set(v)&set(u),set(u)&set(w),set(w)&set(v)
        (x,),(y,),(z,) = set(v)-{a,c},set(u)-{a,b},set(w)-{b,c}
        check(set(group)=={a,b,c}, "wrong triangle")
        same = (adjacent(v,x)==(a,c),adjacent(u,y)==(b,a),adjacent(w,z)==(c,b))
        check(len(set(same))==1, "not a facial triangle")
        self.add(self.next,(x,y,z) if same[0] else (x,z,y))
        self.next += 1
        self.film.append(("tri",a,z,b,x,c,y))


def build(k, b):
    """Generate a complete half. Two zips, two contractions per added ring."""
    phi,ds = setting(k,b)
    g = dual(belts(4,k))
    names = index(k)

    def edge(x,y):
        return names[tuple(sorted((x,y)))]

    def A(l,i):
        return 4*l+(i%4)

    pole = [edge(4*k,i) for i in range(4)]
    game = Cut(g)
    for l in range(k-1):
        p = side(k,b,l)
        for j in (p,p+2):
            a = A(l,j)
            game.zip(pole[j])
            game.triangle([min(edge(a,A(l,j-1)),edge(a,A(l,j+1))),
                           edge(a,A(l+1,j-1)),edge(a,A(l+1,j))])
        pole = [edge(A(l,i+int(i%2==p)),A(l+1,i)) for i in range(4)]

    def rename(i):
        return base_corner(k,phi,i)

    base = [pole[(x+phi)%4] if y==4 else edge(rename(x),rename(y)) for x,y in index(1)]
    now = base[:]
    for e in (8,5,4,3):
        tr = game.zip(now[e])
        now = [tr.get(r,r) for r in now]
    check(not game.stars and len(game.film)==4*k, "not closed")
    return g,tuple(game.film),[base[i] for i in ds],base


def attach_rung(g, i, j):
    """Specialize the insertion in six.py to one requested rung. Running
    every possible inverse at the last step is unnecessary on long belts.
    """
    check(i != j and any(i in f and j in f for f in faces(g)), "nonlocal insertion")
    n = max(e for v in g for e in v)+1
    for a in [r for r,t in enumerate(g) if i in t]:
        for b in [r for r,t in enumerate(g) if j in t]:
            h = tuple(tuple(n if e==i and v==a else n+1 if e==j and v==b else e
                            for e in t) for v,t in enumerate(g))
            h += ((n+2,n+1,n),(n+2,i,j))
            try:
                faces(h)
            except ValueError:
                continue
            cut = Cut(h)
            cut.zip(n+2)
            check(tuple(cut.stars[q] for q in range(len(g)))==g, "rung does not undo")
            return h,cut.film[0]
    raise ValueError("nonplanar patch")


def attach(k, z, x, y):
    choice = choose(k,z,x,y)
    g,path,dots,_ = build(k,choice["lamp"])
    names = index(k)
    i,j = (names[tuple(sorted((z,m)))] for m in (x,y))
    check(dots == [names[tuple(t)] for t in choice["dots_as_face_pairs"]], "mark names")
    h,m = attach_rung(g,i,j)
    return dict(selection=choice, net=h, half=(m,)+path, dots=dots)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("k", type=int, help="number of four-vertex rings")
    p.add_argument("z", type=int, help="common face")
    p.add_argument("x", type=int, help="first neighboring face")
    p.add_argument("y", type=int, help="second neighboring face")
    p.add_argument("--film", action="store_true", help="emit the full graph and half-movie")
    a = p.parse_args()
    print(json.dumps((attach if a.film else choose)(a.k,a.z,a.x,a.y),separators=(",",":")))
