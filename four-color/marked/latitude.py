"""Shared quadrant choices and the odd-ring family. Python 3.10+, standard library.

Locations are 0-based, ordered in rings, then north and south. Each region
has two sign bits (q, p XOR q). Their agreement class is p. A centered
observation connects equal classes. Left, center, right use -1, 0, 1.
"""
from collections import defaultdict

from foam import check
from spheres import belts,oriented
from tours import align


def edge(a,b):
    return (a,b) if a<b else (b,a)


def borders(face):
    a,b,c = face
    return tuple(edge(i,j) for i,j in ((a,b),(b,c),(c,a)))


def inputs(n,k):
    check(type(n) is int and n>=3 and n%2==1,'odd length at least three')
    check(type(k) is int and k>0,'positive number of rings')


def initial(n,k):
    inputs(n,k)
    return tuple(r%2 for r in range(k) for _ in range(n))+(1,k%2)


def program(n,x,bits):
    """Return one changed column per ring, with no second-bit information."""
    inputs(n,len(bits)+1)
    check(type(x) is int and 0<=x<n,'starting column')
    cols = [x]
    for b in bits:
        check(type(b) is int and b in (0,1),'direction bit')
        cols.append((cols[-1]-b)%n)
    return tuple(cols)


def first(n,cols):
    """This also accepts broken paths for the negative tests."""
    out = list(initial(n,len(cols)))
    for i,c in enumerate(cols):
        check(type(c) is int and 0<=c<n,'bad column')
        out[i*n+c] ^= 1
    return tuple(out)


def turn(state,slant):
    a,b = state
    return (1-b,a) if slant else (b,1-a)


def compile_plan(n,start,bits,state=(0,0)):
    """Return first and second bit functions in the same order as spheres.belts."""
    check(len(state)==2 and all(type(x) is int and x in (0,1) for x in state),'state')
    cols = program(n,start,bits)
    out = []
    north = state[0]^1
    for r,c in enumerate(cols):
        a,b = state
        out.extend(a if j==c else b^(((j-c)%n)&1) for j in range(n))
        if r<len(bits):
            state = turn(state,bits[r])
    out.extend((north,state[0]^1))
    return first(n,cols),tuple(out)


def decode(n,p,q):
    """Reject a table outside the minimum family. Poles and all unobserved bits checked."""
    check(len(p)==len(q) and len(p)>=3,'two equal arrays')
    inputs(n,1)
    k,rest = divmod(len(p)-2,n)
    inputs(n,k)
    check(not rest and all(type(x) is int and x in (0,1) for v in (p,q) for x in v),'shape')
    cols = []
    for i in range(k):
        change = [j for j in range(n) if p[n*i+j]!=i%2]
        check(len(change)==1,'need one change per ring')
        cols.extend(change)
    bits = tuple(int(x!=y) for x,y in zip(cols,cols[1:]))
    x = cols[0]
    state = (q[x],1-q[(x+1)%n])
    check(compile_plan(n,x,bits,state)==(tuple(p),tuple(q)),'not a minimum record')
    return x,bits,state


def position(p,q,i,j):
    """The directed position. The first bit of the angle is q[i]."""
    if p[i]==p[j]:
        check(q[i]!=q[j],'same signs')
        return 0
    return 1 if p[i]^q[i]^q[j] else -1


def centers(ts,p):
    """A set of unoriented primal pairs, also the names of the corresponding dual edges."""
    return {e for face in ts for e in borders(face) if p[e[0]]==p[e[1]]}


def groups(n,ts,M):
    """Test a proposed centered set, with no coloring input.

    Input triangles cover all edges. The planar sphere assumption is an
    external fact about the construction. We verify both ways to group
    the sides directly and check the first split even if implied by faces.
    """
    arcs = oriented(ts)
    E = sorted((i,j) for i,j in arcs if i<j)
    check({x for e in E for x in e}==set(range(n)) and M<=set(E),'sites or middle edges')
    mids = sorted(M)
    sides = sorted(set(E)-M)
    ids = {e:i for i,e in enumerate(sides)}
    joins = []
    for i,f in enumerate(ts):
        v = [ids[e] for e in borders(f) if e not in M]
        if len(v)!=2:
            return dict(reason='face',face=i)
        joins.append((*v,1))
    split = align(n,[(i,j,int((i,j) not in M)) for i,j in E])
    if split.conflict:
        return dict(reason='split',conflict=tuple(E[t] for t in split.conflict))
    blocks = align(n,[(i,j,0) for i,j in mids]).parts
    channels = defaultdict(list)
    for a,b in sides:
        channels[edge(blocks[a],blocks[b])].append((a,b))
    ring_ids = align(len(ids),[(i,j,0) for i,j,_ in joins]).parts
    loops = defaultdict(list)
    for t,e in enumerate(sides):
        loops[ring_ids[t]].append(e)
    check(sorted(loops.values())==sorted(channels.values()),'local and global grouping mismatch')
    inner = align(n,[(i,j,1) for i,j in mids])
    check(bool(inner.conflict)==any(len(v)%2 for v in loops.values()),'parity comparison')
    return dict(reason='odd' if inner.conflict else 'ok',p=split.labels,q=inner.labels,
                bands=tuple(tuple(f) for f in loops.values()),components=blocks,
                conflict=tuple(mids[t] for t in inner.conflict))


def move(n,ts,M,change):
    """Flip precisely the requested independent bands of a feasible plan."""
    result = groups(n,ts,M)
    check(result['reason']=='ok','need a feasible centered pattern')
    which = set(change)
    check(which<=set(range(len(result['bands']))),'band number')
    flip = {e for t in which for e in result['bands'][t]}
    eqs = [(i,j,int((i,j) in flip)) for i,j in oriented(ts) if i<j]
    f = align(n,eqs)
    check(not f.conflict,'missing face integral')
    return result['p'],tuple(x^y for x,y in zip(result['q'],f.labels))


def heal(n,E,p,u):
    """Return a second assignment after changing p[u], or expose one obstruction.

    Failure type core is an odd closed walk avoiding u.
    Failure type join names two new neighbors with incompatible signs.
    """
    check(type(u) is int and 0<=u<n and len(p)==n,'site')
    check(all(0<=i<j<n for i,j in E) and all(t in (0,1) for t in p),'graph')
    core = [(i,j,1) for i,j in E if u not in (i,j) and p[i]==p[j]]
    base = align(n,core)
    if base.conflict:
        return 'core',tuple(core[i][:2] for i in base.conflict)
    flips = {}
    for i,j in E:
        if u in (i,j) and p[i]!=p[j]:
            a = j if i==u else i
            old = flips.setdefault(base.parts[a],a)
            if base.labels[a]!=base.labels[old]:
                return 'join',(old,a)
    q = [v^base.labels[flips.get(t,t)] for v,t in zip(base.labels,base.parts)]
    q[u] = 1
    return 'ok',tuple(q)
