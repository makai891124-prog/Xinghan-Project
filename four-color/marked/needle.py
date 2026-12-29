"""An exact two-sided contraction for the dot choices of FifteenNeedleRings.

The input is a list of incident triples and a set M meeting each triple once.
Each edge is processed at its LAST occurrence, as in the Lean dedup. An open
cut uses a sparse table indexed only by its outstanding edge labels. There
is no threshold or truncation. Width, and thus worst-case cost, can grow.
"""
from collections import Counter
from itertools import permutations

from foam import check
from latitude import centers,edge,first,program
from spheres import belts,dual,oriented


# Indices 0,1,2 are the EXPONENTS on a leg. Coefficients are 0,1,w,w^2
# in the basis (1,w) represented by the integers 0,1,2,3 under XOR.
MUL = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
LOCAL = tuple(permutations(range(3)))


def schedule(stars):
    """Return cuts and the order of the three tensor legs at each step."""
    counts = Counter(e for t in stars for e in t)
    check(all(type(e) is int and counts[e]==2 for e in counts),'need two uses of each edge')
    check(set(counts)==set(range(len(counts))),'name edges consecutively')
    s = ()
    for t in stars:
        check(len(t)==3 and len(set(t))==3,'need three distinct names per star')
        past = tuple(e for e in t if e in s)
        future = tuple(e for e in t if e not in s)
        common = tuple(e for e in s if e not in t)
        r = common+future
        yield s,r,past,future
        s = r
    check(not s,'unclosed leg')


def step(cut,msg,d,pin=(),backwards=False):
    """Apply a tensor once. A summed dot fixes the corresponding exponent to 0."""
    s,r,past,future = cut
    costs = tuple(d[e] for e in past)
    fixed = tuple(i for i,e in enumerate(past) if e in pin)
    table = {}
    for colors in LOCAL:
        if any(colors[i] for i in fixed):
            continue
        weight = 1+sum(x*y for x,y in zip(costs,colors))%3
        left,right = colors[:len(past)],colors[len(past):]
        if backwards:
            left,right = right,left
        table.setdefault(left,[]).append((right,MUL[weight]))
    if backwards:
        s,r,past,future = r,s,future,past
    source = tuple(s.index(e) for e in past)
    proj = tuple((0,s.index(e)) if e in s else (1,future.index(e)) for e in r)
    out = {}
    for a,x in msg.items():
        for b,mul in table.get(tuple(a[t] for t in source),()):
            key = tuple((b if k else a)[t] for k,t in proj)
            out[key] = out.get(key,0)^mul[x]
    return {k:v for k,v in out.items() if v}


def overlap(a,b):
    if len(a)>len(b):
        a,b = b,a
    v = 0
    for t,x in a.items():
        v ^= MUL[x][b.get(t,0)]
    return v


def evaluate(stars,d,pin=()):
    """Independent forward pass for a single choice or a constrained sum."""
    stars = tuple(stars)
    check(2*len(d)==3*len(stars) and all(type(x) is int and x>=0 for x in d),'dots')
    check(all(type(e) is int and 0<=e<len(d) for e in pin),'invalid restriction')
    msg = {():1}
    for cut in schedule(stars):
        msg = step(cut,msg,d,pin)
    return msg.get((),0)


def choose(stars,middle,base):
    """Start at base. Greedily retain the first nonzero child, testing all three.

    An edge in middle starts bare. A zero initial pool only rejects this
    pooled query. It is not a general certificate that no dots work.
    """
    stars = tuple(stars)
    work = list(base)
    check(2*len(work)==3*len(stars) and all(type(x) is int and 0<=x<=2 for x in work),'dots')
    M = set(middle)
    check(all(type(e) is int and 0<=e<len(work) and work[e]==0 for e in M),'initial dots')
    check(all(len(M.intersection(t))==1 for t in stars),'one middle edge per star')
    cuts = list(schedule(stars))
    # In reverse, future dot choices are still summed. In forward motion
    # choices are fixed as soon as their edges are about to disappear.
    right = [{():1}]
    for cut in reversed(cuts):
        right.append(step(cut,right[-1],work,M,True))
    if not right[-1].get((),0):
        return None
    left = {():1}
    size_r = max(map(len,right))
    size_l = 1
    trace = []
    for cut in cuts:
        prev = overlap(left,right.pop())
        check(prev==1,'inconsistent earlier cut')
        loc = M.intersection(cut[2])
        if loc:
            e, = loc
            cand = []
            for value in range(3):
                work[e] = value
                cand.append(step(cut,left,work))
            a,b,c = row = tuple(overlap(z,right[-1]) for z in cand)
            check(set(row)<={0,1} and (a^b^c)==prev,'broken three-way sum')
            work[e] = row.index(1)
            trace.append((e,row))
            left = cand[work[e]]
        else:
            left = step(cut,left,work)
        size_l = max(size_l,len(left))
    check(left=={():1} and len(trace)==len(M),'final reading')
    return dict(d=tuple(work),trace=tuple(trace),width=max((len(t[1]) for t in cuts),default=0),
                left=size_l,right=size_r)


def setup(n,k,start=0,path=None):
    """Generate the uncolored instance in the same face order as Lean."""
    if path is None:
        path = (1,)*(k-1)
    check(k>0 and len(path)==k-1,'path length')
    p = first(n,program(n,start,path))
    faces = belts(n,k)
    E = tuple(sorted((i,j) for i,j in oriented(faces) if i<j))
    ids = {e:i for i,e in enumerate(E)}
    M = {ids[e] for e in centers(faces,p)}
    tip = ids[edge(start,(start+1)%n)]
    return dual(faces),M,tip,E


def generate(n,k,start=0,path=None):
    stars,M,tip,E = setup(n,k,start,path)
    d = [0]*len(E)
    d[tip] = 1
    row = choose(stars,M,d)
    check(row and row['d'][tip]==1,'empty pool or moving anchor')
    return row


def main():
    import argparse
    import json
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument('n',type=int,nargs='?',default=5)
    a.add_argument('k',type=int,nargs='?',default=2)
    a.add_argument('--start',type=int,default=0)
    a.add_argument('--path',help='use 0 for straight, 1 for slant, k-1 characters')
    a.add_argument('--full',action='store_true',help='include ordered edge pairs and decisions')
    p = a.parse_args()
    path = None if p.path is None else tuple(map(int,p.path))
    stars,M,tip,E = setup(p.n,p.k,p.start,path)
    row = generate(p.n,p.k,p.start,path)
    d, trace = row.pop('d'),row.pop('trace')
    out = dict(vertices=len(stars),edges=len(E),middle=len(M),tip=tip,
               dots=sum(d),marked=sum(bool(i) for i in d),
               reading=evaluate(stars,d),**row)
    if p.full:
        out.update(pairs=E,mark=d,release=trace)
    print(json.dumps(out))


if __name__=='__main__':
    main()
