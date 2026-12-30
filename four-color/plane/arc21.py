"""Two embedded graphs where a chosen four-neighbour interval cannot alternate.
Run with Python 3.10+ without optimization. No data file or solver required.
The two rotations were found with Brinkmann and McKay's plantri 5.8.
"""
from collections import Counter
from itertools import combinations

DATA = (
    ("bcdefg,aghijc,abjkld,aclme,admnf,aenog,afohb,bgopi,bhpqj,biqrkc,cjrstl,cktmd,dltne,emtsuof,fnuphg,houqi,ipurj,jqusk,krunt,ksnml,nsrqpo", 2, 0, 20),
    ("bcdefg,aghic,abijklmd,acmne,adnof,aeopg,afphb,bgpqi,bhqjc,ciqrk,cjrsl,ckstm,cltnd,dmtoe,entupf,fouqhg,hpurji,jqusk,krutl,lsuonm,otsrqp", 20, 4, 24),
)


def read(rotation):
    return [[ord(c)-ord("a") for c in word] for word in rotation.split(",")]


def check_sphere(A):
    """Check the combinatorial surface and connectivity under four deletions."""
    n = len(A)
    assert n > 5
    darts = set()
    for u, row in enumerate(A):
        assert u not in row and len(row) == len(set(row)) >= 5
        for v in row:
            assert 0 <= v < n and u in A[v]
            darts.add((u, v))
    unseen = set(darts)
    faces = 0
    while unseen:
        start = u, v = next(iter(unseen))
        for _ in range(3):
            unseen.remove((u, v))
            u, v = v, A[v][A[v].index(u)-1]
        assert start == (u, v)
        faces += 1
    assert n - len(darts)//2 + faces == 2
    for k in range(5):
        for deleted in combinations(range(n), k):
            allowed = set(range(n)).difference(deleted)
            todo = [allowed.pop()]
            while todo:
                for v in A[todo.pop()]:
                    if v in allowed:
                        allowed.remove(v)
                        todo.append(v)
            assert not allowed
    return n, len(darts)//2, faces


def paint(A):
    """Enumerate colorings normalized on one fixed triangle."""
    n = len(A)
    order = next([u,v,w] for u in range(n) for v,w in combinations(A[u],2) if w in A[v])
    assert all(v in A[u] for u, v in combinations(order, 2))
    c = [-1]*n
    for i, u in enumerate(order):
        c[u] = i
    earlier = {}
    while len(order) < n:
        unused = sorted(set(range(n)).difference(order))
        x = max(unused, key=lambda j: sum(y in order for y in A[j]))
        earlier[x] = [y for y in A[x] if y in order]
        order.append(x)

    def visit(i):
        if i == n:
            assert all(c[u] != c[v] for u in range(n) for v in A[u])
            yield tuple(c)
            return
        x = order[i]
        banned = {c[j] for j in earlier[x]}
        for v in range(4):
            if v not in banned:
                c[x] = v
                yield from visit(i+1)
        c[x] = -1

    yield from visit(3)


def expand(A, x, start):
    """Separate a degree-five point along four consecutive neighbours of x."""
    B = [row[:] for row in A]
    cyc = B[x][start:] + B[x][:start]
    a, b, c, d = cyc[:4]
    z = len(B)
    B[x] = [a, z] + cyc[3:]
    B.append([a, b, c, d, x])
    B[a].insert(B[a].index(x), z)
    B[d].insert(B[d].index(x)+1, z)
    for u in (b, c):
        B[u][B[u].index(x)] = z
    return B


def nontrivial_fives(A):
    n = len(A)
    hits = 0
    for deleted in combinations(range(n), 5):
        allowed = set(range(n)).difference(deleted)
        sizes = []
        while allowed:
            todo = [allowed.pop()]
            size = 0
            while todo:
                size += 1
                for v in A[todo.pop()]:
                    if v in allowed:
                        allowed.remove(v)
                        todo.append(v)
            sizes.append(size)
        if len(sizes) >= 2 and (len(sizes) > 2 or min(sizes) > 1):
            hits += 1
    return hits


def contraction_readings(A):
    """One count per color permutation orbit, normalized on a fixed triangle."""
    p = A[-1]
    assert len(p) == 5
    holes = [[i for i in row if i != len(A)-1] for row in A[:-1]]
    marks = [0]*5
    twins = [0]*5
    out = []
    for f in paint(holes):
        w = [f[i] for i in p]
        slots = {s for s in range(5) if w[(s+1)%5] == w[(s+3)%5]}
        assert len(slots) in (1, 2)
        if len(slots) == 1:
            marks[slots.pop()] += 1
        else:
            starts = [s for s in range(5) if {s, (s+1)%5} == slots]
            assert len(starts) == 1
            twins[starts[0]] += 1
    for i, x in enumerate(p):
        H = [row[:] for row in holes]
        for j in p:
            if j != x and j not in H[x]:
                H[x].append(j)
                H[j].append(x)
        counts = Counter()
        a, b, c, d = (p+p)[i+1:i+5]
        for f in paint(H):
            counts[f[a] == f[c], f[b] == f[d]] += 1
        line = (counts[1, 1], counts[1, 0], counts[0, 1], counts[0, 0])
        assert line == (twins[i], marks[i], marks[(i+1)%5], marks[(i+3)%5])
        assert twins[i] + marks[(i+2)%5] == twins[(i+1)%5] + marks[i]
        out.append(line)
    return out


def check_arc(rotation, x, start, final_count):
    A = read(rotation)
    assert check_sphere(A) == (21, 57, 38)
    assert nontrivial_fives(A) == 0
    a, b, c, d = (A[x] * 2)[start:start+4]
    pattern = Counter()
    for f in paint(A):
        pattern[f[a] == f[c], f[b] == f[d]] += 1
    assert pattern == {(True, False): 20, (False, True): 20, (False, False): final_count}
    B = expand(A, x, start)
    assert check_sphere(B) == (22, 60, 40)
    assert nontrivial_fives(B) == 0
    proper = list(paint(B))
    assert len(proper) == (96 if final_count == 20 else 120)
    print(f"center {x}, arc {a} {b} {c} {d}, counts", dict(pattern))
    rows = contraction_readings(B)
    assert rows[-1] == (0, 20, 20, final_count)
    assert all(t[0] > 0 for t in rows[:-1])
    assert sum(t[0] for t in rows) == len(proper)
    print("contracts", rows)
    print("expanded", len(proper), "example", "".join(map(str, proper[0])))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Re-run without -O to enable all checks")
    for example in DATA:
        check_arc(*example)
