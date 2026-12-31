"""A plane cubic graph in which a minimum monochromatic matching cannot
be extended. All indices below are zero-based. See SIX-OR-EIGHT.md.
Run python -B six_or_eight.py without optimization. Standard library only.
"""
from itertools import combinations

ROWS = ('bcd,aef,agh,aij,bjk,blg,cfm,cni,dho,dpe,eqr,frs,gst,htu,iuv,jvq,'
        'kpw,kxl,lym,mzn,nAo,oBp,qCx,rwy,sxD,tDA,uzB,vAC,wBD,yCz')
ALPHABET = 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'
V = set(range(30))
NB = [[ALPHABET.index(c) for c in r] for r in ROWS.split(',')]
D = {(v, w) for v in V for w in NB[v]}
E = sorted((v, w) for v, w in D if v < w)


def faces():
    assert len(NB) == 30 and len(E) == 45 and len(D) == 90
    assert all(len(r) == 3 for r in NB)
    assert all(a != b and (b, a) in D for a, b in D)
    seen = {0}
    for _ in V:
        seen |= {b for a in seen for b in NB[a]}
    assert seen == V
    f, who = [], {}
    for a in sorted(V):
        for b in NB[a]:
            if (a, b) in who:
                continue
            row = []
            i, j = a, b
            while (i, j) not in who:
                row.append(i)
                who[i, j] = len(f)
                i, j = j, NB[j][(NB[j].index(i)+1) % 3]
            assert (i, j) == (a, b) and len(set(row)) == len(row)
            f.append(row)
    assert len(who) == len(D) and len(V) - len(E) + len(f) == 2
    assert all(who[a, b] != who[b, a] for a, b in E)
    return f, who


def odd_pairings(left, who):
    if not left:
        yield ()
        return
    u = min(left)
    for a, b in E:
        pair = {who[a, b], who[b, a]}
        if u in pair and pair <= left:
            for rest in odd_pairings(left - pair, who):
                yield ((a, b),) + rest


def fill(j):
    chosen = set(j)
    s = {0: 0}
    for _ in V:
        for a, b in D:
            if a in s:
                v = s[a] ^ int((min(a,b), max(a,b)) not in chosen)
                if b in s and v != s[b]:
                    return None
                s[b] = v
    assert set(s) == V
    return {i for i in V if s[i]}


def hall(empty, part):
    for k in range(1, len(part)+1):
        for subset in combinations(sorted(part), k):
            n = {j for i in subset for j in NB[i]} & empty
            if len(n) < k:
                return subset, sorted(n)
    return None


def six():
    f, who = faces()
    odd = {i for i,r in enumerate(f) if len(r)%2}
    assert len(odd) == 12 and len(f) == 17
    print('odd faces', sorted(odd))
    for i,row in enumerate(f):
        print(i, *row)
    pairs = list(odd_pairings(odd, who))
    assert len(pairs) == 6
    for j in pairs:
        p = fill(j)
        hits = {w for e in j for w in e}
        empty = V-hits
        assert p is not None and len(hits) == 12
        obstruction = hall(empty, p & empty)
        assert obstruction is not None
        print('edges', j, 'one side', len(p), 'Hall obstruction', obstruction)


def eight():
    p = {2, 3, 4, 5, 12, 13, 14, 15, 16, 17, 18, 23, 25, 26, 28}
    j = {(a, b) for a, b in E if (a in p) == (b in p)}
    rest = {(2, 6), (3, 9), (4, 10), (5, 11), (13, 19), (14, 20), (22, 28)}
    matching = rest | j
    assert len(p) == 15 and len(j) == 8 and fill(j) == p
    assert matching <= set(E) and len(matching) == 15
    assert {v for e in matching for v in e} == V
    assert all((a in p) != (b in p) for a, b in set(E)-matching)
    print('eight', sorted(j), 'add', sorted(rest))


if __name__ == '__main__':
    six()
    eight()
