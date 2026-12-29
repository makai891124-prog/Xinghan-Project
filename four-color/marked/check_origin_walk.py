"""Independent checks of origin_walk. Python 3.10+. Tiny enumerations are tests only."""
from collections import Counter
from itertools import combinations,product
from random import Random

from check_probe import direct,tait
from foam import check
from probe import Return
from tours import twice
from origin_walk import Record, observe, test, walk, lift, tag, minus, turn


def star_trial():
    """K4 triangles, also the faces of a tetrahedron. Its dual has four stars."""
    vertices = range(4)
    edges = list(combinations(vertices,2))
    faces = list(combinations(vertices,3))
    dual = [tuple(edges.index(e) for e in combinations(f,2)) for f in faces]
    net = Return(dual)
    dots = net.mark()
    check(dots and net.read(dots)==1,'K4 mark')
    states = list(tait(net))
    check(len(states)==6 and direct(states,dots)==1,'K4 direct')
    actual = set()
    odd = 0
    for w in product(range(4),repeat=4):
        points = lift(((0,0),(5,0),(0,5),(1,1)),w)
        par = all(twice([points[i] for i in f])%2 for f in faces)
        check(par==(len(set(w))==4),'triangle condition')
        if par:
            # F4 direction differences, name the three nonzero values consistently.
            actual.add(tuple((w[i]^w[j])-1 for i,j in edges))
            odd += 1
    check(odd==24 and actual==set(states),'all six dual states')
    return dots


def examples():
    pts = [(0,0),(2,0),(3,1),(1,3)]
    rec = [observe(pts,i,(i+1)%4,(i,2),i) for i in range(4)]
    got = test(4,rec)
    check(twice(pts)==10 and got.flips==(0,1,1,0) and got.labels==(0,1,2,3),'quadrilateral')
    p = [(0,0),(1,2),(3,3),(2,1)]
    q = [(0,0),(1,2),(2,0),(1,-2)]
    def read(ps,angles):
        return [observe(ps,i,(i+1)%4,ps[i],a) for i,a in enumerate(angles)]
    a,b = read(p,(0,1,0,1)),read(q,(0,0,0,0))
    check([(r.left,r.right) for r in a]==[(r.left,r.right) for r in b],'hidden angles')
    check(twice(p)==-6 and twice(q)==-8,'distinct areas')
    data = [Record(i%2,1-i%2,(0,0),(d,0),0) for i,d in enumerate((1,1,-1,-1))]
    check(walk(data,[1,2,3,4])[1]==(0,0) and test(2,data).reason=='movement','false return')
    for p in ((0,0),(1,0),(-2,3),(10**88,41)):
        for t in range(-12,12):
            check(turn(turn(p,t),-t)==p,'invert quarter turn')
    check(test(0,[]).reason=='ok','empty graph')
    for f,args in ((observe,(pts,0,0)),(observe,(pts,-1,1)),(lift,(pts,[0]*4,12)),
                   (tag,((True,0),)),(test,(2,[Record(0,1,(0.,1),(2,2),0)])),
                   (walk,(rec,[1,4])),(walk,(rec,[0]))):
        try:
            f(*args)
        except ValueError:
            continue
        raise ValueError('invalid input accepted')


def grid4():
    edges = tuple(combinations(range(4),2))
    counts = Counter()
    for x in product(range(4),repeat=4):
        pts = [(q%2,q//2) for q in x]
        for bits in range(1<<len(edges)):
            selected = [e for i,e in enumerate(edges) if (bits>>i)&1]
            good = any(all((f[a]^f[b])==(x[a]==x[b]) for a,b in selected)
                       for f in product((0,1),repeat=4))
            rec = [observe(pts,a,b,(i-3,i+4),i) for i,(a,b) in enumerate(selected)]
            g = test(4,rec)
            check(g.reason==('ok' if good else 'area'),'cut check')
            audit(g,rec)
            counts[g.reason] += 1
    return counts


def audit(g,rec):
    if g.reason=='ok':
        check(all(g.labels[z.a]!=g.labels[z.b] for z in rec),'repaired edge')
        check(all(minus(g.positions[z.b],g.positions[z.a])==z.delta() for z in rec),'offsets')
        return
    v,d,b,t = walk(rec,g.cycle)
    check(v[0]==v[-1],'cycle')
    if g.reason=='movement':
        check(d!=(0,0),'nonzero sum')
    else:
        check(g.reason=='area' and d==(0,0) and b%2==t!=len(g.cycle)%2,'area conflict')
        check(twice([g.positions[i] for i in v])==b,'signed area')


def random_trials():
    rng = Random(27863)
    count = Counter()
    triples = steps = 0
    for t in range(1200):
        n = rng.randint(2,12)
        def num():
            return rng.randrange(-10**40,10**40) if t%17==0 else rng.randint(-10,10)
        pts = [(num(),num()) for _ in range(n)]
        w = [rng.randrange(4) for _ in range(n)]
        z = lift(pts,w)
        check(list(map(tag,z))==w,'arbitrary tags')
        for f in combinations(range(n),3):
            b = twice([pts[i] for i in f])
            if b:
                check(b*twice([z[i] for i in f])>0,'oriented triple')
                triples += 1
        v = [0]
        for _ in range(rng.randint(1,48)):
            v.append((v[-1]+rng.randrange(1,n))%n)
        if v[-1]:
            v.append(0)
        rec = [observe(pts,i,j,(num(),num()),rng.randint(-11,11)) for i,j in zip(v,v[1:])]
        nodes,d,b,par = walk(rec,range(1,len(rec)+1))
        check(nodes==tuple(v) and d==(0,0) and b==twice([pts[i] for i in v]) and par==b%2,'walk')
        steps += len(rec)
        if t%3==0:
            r = rng.randrange(len(rec))
            a = rec[r]
            rec[r] = Record(a.a,a.b,a.left,(a.right[0]+2,a.right[1]),a.angle)
        rng.shuffle(rec)
        g = test(n,rec)
        check((g.reason=='movement')==(t%3==0),'step corruption')
        audit(g,rec)
        count[g.reason] += 1
    return count,steps,triples


if __name__=='__main__':
    examples()
    print('PASS K4',star_trial())
    print('PASS 4 vertices',grid4())
    print('PASS moving',random_trials())
