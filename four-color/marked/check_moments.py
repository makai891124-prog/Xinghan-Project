"""Independent checks by colored cells and polynomial denominators.

Run AFTER the incidence construction. No branch of moments.certificate imports
this code. Graph samples check implementation and hypotheses only.
"""
from __future__ import annotations
from itertools import combinations_with_replacement,product
from collections import Counter
from pathlib import Path
import json
from random import Random
from foam import THETA,TETRA,DODECA,check,faces,reductions
from graft import Side,Piece,intersection,rotations,merged,rational_pair
from check_foam import cells,poly,PAIRS
from moments import movie,certificate,coordinates,weights,trace_value
from policy import trail
from spheres import dual,belts

HERE=Path(__file__).parent/'checks'

def half(m):
    disks,_,con,t,a,rim=cells(m.net,m.film)
    return Side(len(disks),{i:rim[j] for i,j in m.transform.items()},con,t,a)

def section(a,b):
    return Piece(a.net,(half(a),half(b)),())

def raw(piece):
    ix,states=intersection(piece)
    V=len(piece.net)
    terms=[]
    for s in states:
        cols={i:s[ix[0][k]] for i,k in piece.sides[0].edge.items()}
        check(all(len({cols[i] for i in v})==3 for v in piece.net),'bad interface')
        half_chi=[]
        for i,j in PAIRS:
            q=0
            for side,remap in zip(piece.sides,ix):
                rim=sum(s[remap[f]] in (i,j) for f in side.edge.values())
                disks=sum(s[f] in (i,j) for f in remap)
                check(rim==V,'paired arcs')
                q+=V+side.tetra-(rim+side.arcs)+disks
            check(q%2==0,'odd Euler number')
            half_chi.append(q//2)
        terms.append((cols,tuple(half_chi)))
    return terms

def cleared(terms,dots):
    common=[max([0]+[x[i] for _,x in terms]) for i in range(3)]
    den=poly((0,0,0),common)
    num=set()
    for c,w in terms:
        check(sum(w)==len(dots),'wrong ordinary degree')
        q=Counter(c[i] for i in dots)
        num^=poly(tuple(q[i] for i in range(3)),[a-b for a,b in zip(common,w)])
    check(den and (not num or num==den),'not a bit after clearing')
    return int(num==den)

def echelon(vectors):
    # Each input is a tuple of F4 values in a fixed polynomial basis.
    d={}
    for v in vectors:
        w=sum(int(x)<<(2*i) for i,x in enumerate(v))
        while w:
            j=w.bit_length()-1
            if j in d:
                w^=d[j]
            else:
                d[j]=w
                yield tuple((w>>(2*i))&3 for i in range(len(v)))
                break

def independent_threshold(piece,terms):
    """Direct binary span of marked products on normalized cell colorings."""
    anchor=piece.net[0]
    reps=[(c,w) for c,w in terms if tuple(c[i] for i in anchor)==(0,1,2)]
    check(6*len(reps)==len(terms),'not free relabeling')
    if not reps:
        return None
    # Color labels are 0,1,2, meaning powers of w. The denominator for
    # colors i,j is the root with exponent 3-i-j.
    logweight=[(-sum((3-i-j)*a for (i,j),a in zip(PAIRS,w)))%3 for c,w in reps]
    phase={tuple(c[e] for c,w in reps) for e in piece.sides[0].edge}
    initial=tuple(i+1 for i in logweight)
    basis=[initial]
    for k in range(2*len(reps)+1):
        if any(sum(x in (2,3) for x in b)%2 for b in basis):
            return k
        prior=len(basis)
        nxt=list(echelon(tuple(0 if x==0 else 1+(x-1+j)%3 for x,j in zip(b,p))
                         for p in sorted(phase) for b in basis))
        if len(nxt)==prior:
            raise ValueError('trace remained zero on the stable subspace')
        basis=nxt
    raise ValueError('missing trace')

def audit(a,b,record=None):
    r=record if record is not None else certificate(a,b)
    piece=section(a,b)
    terms=raw(piece)
    threshold=independent_threshold(piece,terms)
    check(threshold==r.get('threshold'),'threshold mismatch')
    if not terms:
        check(r['status'] in ('forced_zero','zero_function'),'missing cell solutions')
    else:
        check(all(2*sum(w)==r['twice_budget'] for c,w in terms),'bad degree')
        if r['status']=='one':
            check(cleared(terms,r['dots']),'vanished in original polynomial')
        else:
            check(r['status']=='too_few' and r['twice_budget']<2*threshold,'wrong threshold')
    return terms

def stitch(k,e):
    """Cross two copies at the same edge. Put no dots anywhere."""
    s=1+max(k.sides[0].edge)
    tr={i:i+s for i in k.sides[0].edge}
    u=next(h for h,t in enumerate(k.net) if e in t)
    a=tuple(tuple(tr[e] if i==e and h==u else i for i in t) for h,t in enumerate(k.net))
    b=tuple(tuple(e if i==e and h==u else tr[i] for i in t) for h,t in enumerate(k.net))
    halves=tuple(merged(x,x,tr,[(e,e)],False) for x in k.sides)
    return rational_pair(Piece(a+b,halves,()))

def panel():
    data=json.loads((HERE/'panel30.json').read_bytes())
    g=tuple(map(tuple,data['net']))
    check(Counter(map(len,faces(g)))=={5:12,6:5},'not the specified web')
    a,b=(movie(g,data['film'],r) for r in (None,data['rotation']))
    same,new=certificate(a,a),certificate(a,b)
    check(same['status']=='too_few' and same['threshold']==2,'same')
    check(new['status']=='one' and new['dots']==[39],'mixed')
    values={}
    for title,u,result in [('same',a,same),('mixed',b,new)]:
        t=audit(a,u,result)
        keys,lab,rows,d2=coordinates(a,u)
        p=weights(rows)
        lit=[]
        for e in sorted(lab):
            x=cleared(t,[e])
            check(x==trace_value(p,lab,[e],len(keys)-2),'single-dot mismatch')
            if x:lit.append(e)
        check(len(lit)==(0 if title=='same' else 30),'wrong dot pattern')
        values[title]=dict(result=result,states=len(t),lit=lit,terms=sorted(p.items()),
                           chi_over_two=sorted({w for c,w in t}))
    # Every column carries its own fixed dot on the inverse image of local 39.
    # Construct all 100 pairings with fresh cells. Check the proposed matrix.
    frames=[movie(g,data['film'],r) for r in rotations(g)]
    check(len(frames)==10,'direct frame count')
    matrix=[]
    for v in frames:
        line=[]
        for u in frames:
            d=next(i for i,j in u.transform.items() if j==39)
            result=certificate(v,u)
            t=audit(v,u,result)
            line.append(cleared(t,[d]))
        matrix.append(line)
    check(all(sum(l)==1 for l in matrix+list(zip(*matrix))),'not a permutation')
    check(all(not matrix[i][i] for i in range(10)),'self term')
    check(all(matrix[i][j]==matrix[j][i] for i,j in product(range(10),repeat=2)),'not symmetric')
    values['matrix']=matrix
    values['pivots']=[m.index(1) for m in matrix]
    values['no_dots']=stitch(section(a,b),39)
    return values

def batch(g,n):
    seen=set()
    out=[]
    for i in range(n):
        q=list(g)
        Random(i).shuffle(q)
        s=trail(tuple(q),'random' if i%3 else 'geometry',720+i)
        u=movie(q,s['steps'])
        key=(tuple(sorted(u.labels.items())),u.factors)
        if key not in seen:
            out.append(u)
            seen.add(key)
    return out

def corner_cases():
    g=dual(belts(5,3))
    group=batch(g,9)
    a=group[7]
    r=certificate(a,a)
    check(r['status']=='zero_function' and not audit(a,a,r),'zero polynomial')
    check(certificate(group[0],group[0],limit=1)['status']=='budget','stopping rule')
    # A global swap of just two edge names breaks correspondence with the fixed host.
    x={i:i for i in a.labels}
    x[0],x[1]=1,0
    try:
        movie(a.net,a.film,x)
    except ValueError as exc:
        check('bad planar rotation' in str(exc),'wrong rejection reason')
    else:
        raise ValueError('broken wiring passed')
    return r

def samples():
    result=[]
    for name,g in [('theta',THETA),('tetra',TETRA),('dodeca',DODECA)]+[
            (f'belt-{n}-{k}',dual(belts(n,k))) for n,k in
            [(4,1),(5,1),(6,1),(4,2),(5,2),(5,3),(6,3)]]:
        moves=batch(g,6)
        pairs=Counter()
        for a,b in combinations_with_replacement(moves,2):
            cert=certificate(a,b)
            audit(a,b,cert)
            pairs[cert['status']]+=1
        result.append(dict(graph=name,halves=len(moves),pairs=pairs))
    return result

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    a=panel()
    b=samples()
    data=(json.dumps(dict(panel=a,checks=b,zero=corner_cases()),separators=(',',':'))+'\n').encode()
    path=HERE/'moments.json'
    if args.write:path.write_bytes(data)
    check(path.read_bytes()==data,'record changed')
    print('PASS thresholds, two sets of 45 positions, 100 cell pairings and 60 vertices')
    print('additional pairings',sum(sum(w['pairs'].values()) for w in b))
