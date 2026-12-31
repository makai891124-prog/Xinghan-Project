"""A two-vertex opening on a triangulated sphere. Python 3.10+, standard library.
Use python -B side_room.py. The mathematical lemmas do not import these results.
"""
from itertools import combinations, permutations
from collections import Counter

from grid_check import ICO, PALETTE, sphere, edges
from weave import fill

SMALL = ('bcdef,afghc,abhid,acije,adjkf,aeklgb,bflmh,bgmic,chmnjd,'
         'dinke,ejnlf,fknmg,glnih,imlkj')
FIRST = ('bcdef,afghc,abhid,acijke,adklf,aelmgb,bfmnh,bgnoic,chojd,'
         'diopk,djpqle,ekqmf,flqng,gmqpoh,hnpji,jonqk,kpnml')
LATER = ('bcdef,afghijklc,ablmd,acmne,adnof,aeogb,bfopqrh,bgrsi,bhstj,'
         'bituk,bjuvl,bkvwmc,clwpnd,dmpoe,enpgf,gonmwq,gpwvxyr,gqysh,'
         'hryzti,iszuj,jtzxvk,kuxqwl,lvqpm,qvuzy,qxzsr,syxut')
INK = set(PALETTE)


def rotation(rows):
    return [[ord(c)-97 for c in row] for row in rows.split(',')]


def cap(rows, x, y):
    """The neighbours of y form a path once x is removed."""
    order = rotation(rows)[y]
    k = order.index(x)
    return order[k+1:] + order[:k]


def options(rows, x, y):
    adj = sphere(rows)
    assert y in adj[x] and len(adj[x]) == 5
    path = cap(rows, x, y)
    assert all(j in adj[i] for i, j in zip(path, path[1:]))
    # For any alternating assignment of two colours there is a global rename
    # making its first two values 0,1. Keep both orders for the unused colours.
    seed = {i: str(k % 2) for k, i in enumerate(path)}
    active = set(range(len(adj))) - {x, y}
    for z in fill(adj, active, INK, seed):
        if all(z[i] != z[j] for i, j in edges(adj) if i in active and j in active):
            yield ''.join(z[i] if i in active else '_' for i in range(len(adj)))


def paint_at(z, x, colour):
    return z[:x] + colour + z[x+1:]


def proper(adj, z, holes=()):
    return (all((c == '_' if i in holes else c in INK) for i, c in enumerate(z))
            and all(z[i] != z[j] for i, j in edges(adj) if i not in holes and j not in holes))


def portion(adj, z, start, allowed):
    got = {start}
    while True:
        new = {j for i in got for j in adj[i] if z[j] in allowed} - got
        if not new:
            return got
        got |= new

def separate(adj, vertices):
    """Return all component sizes after deleting a small vertex set."""
    unseen = set(range(len(adj))) - set(vertices)
    counts = []
    while unseen:
        left = len(unseen)
        stack = [unseen.pop()]
        while stack:
            new = adj[stack.pop()] & unseen
            unseen -= new
            stack.extend(new)
        counts.append(left-len(unseen))
    return sorted(counts)


def cuts(adj):
    vertex = range(len(adj))
    assert all(len(separate(adj, cut)) == 1
               for cut in combinations(vertex, 4))
    # Explicit five-cycles called for in SideRoomGoal. Require two sides
    # containing at least two vertices each.
    out = []
    for cut in combinations(vertex, 5):
        sizes = separate(adj, cut)
        if len(sizes) <= 1 or sizes[-1] >= len(adj) - 6:
            continue
        for tail in permutations(cut[1:]):
            loop = (cut[0],) + tail
            if all(loop[(i+1) % 5] in adj[loop[i]] for i in range(5)):
                out.append((loop, sizes))
                break
    return out


def local_fix(rows, x, y, z):
    """At most one exchange on the exterior followed by the two insertions."""
    adj = sphere(rows)
    r = cap(rows, y, x)
    assert len(r) == 4 and proper(adj, z, (x, y))
    assert {z[i] for i in adj[y]-{x}} == {'0', '1'}

    def finish(w, moved):
        for v in ('2', '3'):
            u = paint_at(w, y, v)
            for c in sorted(INK - {u[j] for j in adj[x]}):
                result = paint_at(u, x, c)
                assert proper(adj, result)
                return result, sorted(moved)
        return None

    direct = finish(z, set())
    if direct:
        return direct
    assert len({z[i] for i in r}) == 4
    for i in range(2):
        a, b = r[i], r[i+2]
        colours = {z[a], z[b]}
        changed = portion(adj, z, a, colours)
        if b in changed:
            continue
        # Put back y in the colour of the *other* inner terminal.
        # The swap avoids y and cannot change its two immediate rim neighbours
        # to its colour. Interior neighbours may change, so verify that too.
        col_y = z[r[1+i]]
        assert col_y not in colours
        u = paint_at(z, y, col_y)
        assert proper(adj, u, (x,))
        assert portion(adj, u, a, colours) == changed
        w = ''.join((z[b] if z[j] == z[a] else z[a]) if j in changed else u[j]
                    for j in range(len(adj)))
        result = paint_at(w, x, z[a])
        assert proper(adj, result)
        return result, sorted(changed)
    raise AssertionError("two disjoint paths with alternating ends")

def replay():
    for rows, centre, counts, pairs, n_cut in [
            (ICO, 0, [4, 4, 4, 4, 4], [20, 0], 0),
            (SMALL, 0, [10, 12, 12, 10, 8], [36, 16], 0),
            (FIRST, 2, [6, 6, 0, 12, 0], [16, 8], 0),
            (LATER, 22, [56, 0, 24, 116, 60], [240, 16], 6)]:
        adj = sphere(rows)
        rim = rotation(rows)[centre]
        barriers = cuts(adj)
        assert len(barriers) == n_cut
        success, sizes = Counter(), []
        for y in rim:
            fillings = list(options(rows, centre, y))
            sizes.append(len(fillings))
            for z in fillings:
                word, changes = local_fix(rows, centre, y, z)
                assert proper(adj, word)
                success[bool(changes)] += 1
        assert sizes == counts and [success[False], success[True]] == pairs
        print(f'n={len(adj)} centre={centre} rim={rim} fixed-name counts={sizes}')
        print(f'  five-cuts={len(barriers)} example={barriers[:1]} direct/one switch={pairs}')
    z = '__132010203231'
    assert z in options(SMALL, 0, 1)
    assert local_fix(SMALL, 0, 1, z) == ('13232020103132', [2, 6, 8, 11, 13])
    print('PASS for these four finite examples')


if __name__ == '__main__':
    replay()
