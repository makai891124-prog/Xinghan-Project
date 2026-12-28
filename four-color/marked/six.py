"""Six one-dot responses on one dodecahedron.

Every map takes the user's edge names to the standard movie. D carries two
dots. Pick the first column where the requested edges differ. No coloring
is input. Optional independent verification of the physical operations uses
the closed surface formula in check_foam.py, after the maps have been fixed.
"""
from collections import Counter
from itertools import combinations,product
from pathlib import Path
import json
from foam import (DODECA,Certificate,faces,check,find,forms,indices,
                  reductions,verify,adjacent)
from sparse import target_bit

ROTATIONS = (
    (28,18,7,17,25,23,13,2,12,20,10,26,8,6,27,15,21,3,1,22,9,16,19,5,29,4,11,14,0,24),
    (1,12,22,24,16,6,17,27,29,11,0,2,20,14,26,5,7,25,19,21,10,3,28,4,18,15,8,23,9,13),
    (16,6,17,27,29,11,1,12,22,24,26,5,7,25,19,21,0,2,20,14,18,15,8,23,9,13,10,3,28,4),
    (0,9,8,7,6,5,4,3,2,1,11,10,19,18,17,16,15,14,13,12,29,28,27,26,25,24,23,22,21,20),
    (15,25,27,19,9,10,20,22,14,4,5,23,17,29,8,0,28,12,24,3,6,21,7,11,18,1,26,2,16,13),
    (26,16,5,15,23,21,11,0,10,28,18,24,6,4,25,13,29,1,9,20,7,14,17,3,27,2,19,12,8,22),
)
BASE, _ = find(DODECA)
SEEDS, ROWS, LABELS = forms(BASE.steps)
DOTS = (0,0,0,2)
DEST = Path(__file__).parent/'checks'/'six.json'


def bitmask(dots):
    """All possible next-dot readings, one coordinate per seed."""
    result=0
    for i in range(len(SEEDS)):
        d=list(dots)
        d[i]+=1
        if max(d)<=2:
            result |= target_bit(ROWS,[2-x for x in d]) << i
    return result


def rotated(t):
    x,y,z=t
    return min(t,(y,z,x),(z,x,y))


def calibrate():
    mask=bitmask(DOTS)
    check(mask==5,'A xor C')
    col=[]
    for r in ROTATIONS:
        check(sorted(r)==list(range(30)), 'map')
        check({rotated(tuple(r[e] for e in t)) for t in DODECA}==
              {rotated(t) for t in DODECA},'not a direct automorphism')
        a=[(LABELS[r[i]]&mask).bit_count() % 2 for i in range(30)]
        check(sum(a)==14,'column weight')
        check(all(sum(a[e] for e in v) in (0,2) for v in DODECA),'unpaired signal')
        col.append(a)
    words=[sum(c[i]<<j for j,c in enumerate(col)) for i in range(30)]
    check(len(set(words))==30 and 0 not in words,'address collision')
    return words


def choose(i,j,words):
    check(0<=i<30 and 0<=j<30 and i!=j,'two different edges needed')
    diff=words[i]^words[j]
    k=next(indices(diff))
    x,y=ROTATIONS[k][i],ROTATIONS[k][j]
    check(target_bit(ROWS+[LABELS[x]^LABELS[y]],[2,2,2,0])==1,'failed marked test')
    return k,x,y


def zipper(g,i,j):
    """Insert inside a common face. Endpoints may already share a vertex.
    Allocate three new edge names, without renaming old vertices or the
    surviving portions of old edges. Use the first consistent orientation.
    """
    check(i!=j and any(i in f and j in f for f in faces(g)),'not cofacial')
    n=1+max(e for t in g for e in t)
    for ai in [h for h,t in enumerate(g) if i in t]:
        for aj in [h for h,t in enumerate(g) if j in t]:
            h=tuple(tuple(n if e==i and a==ai else n+1 if e==j and a==aj else e
                          for e in t) for a,t in enumerate(g))
            h+=((n+2,n+1,n),(n+2,i,j))
            try:
                faces(h)
            except ValueError:
                continue
            move=('zip',n+2,i,n,j,n+1)
            check(dict(reductions(h))[move]==g,'zip does not undo')
            return h,move
    raise ValueError('no planar patch found')


def expand(g,star):
    """Expand a vertex in its plane rotation. Edge n faces the region between x,y."""
    n=max(e for t in g for e in t)+1
    x,y,z=star
    patch=((x,n,n+2),(y,n+1,n),(z,n+2,n+1))
    h=tuple(t for t in g if set(t)!=set(star))+patch
    faces(h)
    move=('tri',n,z,n+1,x,n+2,y)
    g1=dict(reductions(h))[move]
    check(Counter(map(rotated,g1))==Counter(map(rotated,g)),'triangle mismatch')
    return h,move,g1


def reorder(t):
    """Same old edge names, possible reordered vertices. Track the seed numbering."""
    g=t
    path=[]
    for step in BASE.steps:
        def same(m):
            if m[0]!=step[0]:
                return False
            if m[0]=='zip':
                return m[1]==step[1]
            return set(m[1::2])==set(step[1::2])
        match=[q for q in reductions(g) if same(q[0])]
        check(len(match)==1,'not unique')
        m,g=match[0]
        path.append(m)
    check(not g,'unfinished')
    seeds,_,lab=forms(path)
    check(set(seeds)==set(SEEDS),'different seed disks')
    def normal(x):
        return sum(1<<SEEDS.index(seeds[i]) for i in indices(x))
    check(all(normal(lab[i])==LABELS[i] for i in LABELS),'rotation changed labels')
    return tuple(path),tuple(DOTS[SEEDS.index(i)] for i in seeds)


def audit_pair(g,film,dots):
    from check_foam import rational
    cert=Certificate(film,dots)
    verify(g,cert)
    return rational(g,cert)['admissible']


def direct_checks(words):
    pairs={tuple(sorted(p)) for f in faces(DODECA) for p in combinations(f,2)}
    direct=Counter()
    for i,j in sorted(pairs):
        _,x,y=choose(i,j,words)
        h,m=zipper(DODECA,x,y)
        direct[audit_pair(h,(m,)+BASE.steps,DOTS)]+=1
    # New pentagon. The prescribed edge i is split. The two sides b,c
    # meet at the vertex to expand, with old opposite edge j.
    pentagons=Counter()
    for f in faces(DODECA):
        for b,c in zip(f,f[1:]+f[:1]):
            v,=[t for t in DODECA if b in t and c in t]
            j,=set(v)-{b,c}
            for i in sorted(set(f)-{b,c}):
                k,x,y=choose(i,j,words)
                r=ROTATIONS[k]
                arms=tuple(r[e] for e in v)
                star=adjacent(arms,y)+(y,)
                h,m,g1=expand(DODECA,star)
                a,n=zipper(h,x,m[1])
                check(any(len(t)==5 and n[1] in t and m[3] in t and m[5] in t
                          for t in faces(a)),'pentagon missing')
                old,d=reorder(g1)
                pentagons[audit_pair(a,(n,m)+old,d)]+=1
    return dict(cofacial=dict(direct),pentagon=dict(pentagons))


def record():
    words=calibrate()
    for i,j in combinations(range(30),2):
        choose(i,j,words)
    stats=direct_checks(words)
    check(sum(stats['cofacial'].values())==120,'cofacial count')
    check(sum(stats['pentagon'].values())==180,'pentagon count')
    print(stats)
    return dict(rotation=DODECA,standard=BASE.steps,disks=SEEDS,forms=ROWS,
                labels=[LABELS[i] for i in range(30)],dots=DOTS,response=bitmask(DOTS),
                maps=ROTATIONS,addresses=words,distinct_pairs=435,closed_checks=stats)


if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser()
    ap.add_argument('--write',action='store_true')
    ap.add_argument('--pair',nargs=2,type=int)
    args=ap.parse_args()
    if args.pair:
        i,j=args.pair
        words=calibrate()
        k,x,y=choose(i,j,words)
        print(f'{i}: {words[i]:06b}, {j}: {words[j]:06b}')
        print('reading (from 1)',k+1,'standard edges',x,y,'D,D gives 1')
        print('common face:',any(i in f and j in f for f in faces(DODECA)))
    else:
        body=(json.dumps(record(),separators=(',',':'))+'\n').encode()
        if args.write:
            DEST.write_bytes(body)
        check(DEST.read_bytes()==body,'replay mismatch')
        print('PASS six readings and physical insertions')
