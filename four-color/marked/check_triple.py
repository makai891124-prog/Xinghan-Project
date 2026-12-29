"""Independent tests of open partial sums, common ports, cheapest joins and executable Lean."""
from __future__ import annotations
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, permutations, product
from math import comb
from pathlib import Path
import argparse
import json
import os
import subprocess

import branch
from check_probe import tait, direct
from foam import check
from probe import Return
import triple as T

PORTS=(0,1,2)
ORDERS=list(permutations(PORTS))
THREE=range(3)


def positions(m,k):
    for word in combinations_with_replacement(range(m),k):
        if k<3 or max(Counter(word).values())<=2:
            yield word


def tag(m,k):
    d=[0]*m
    for i in k:d[i]+=1
    return tuple(d)


def raw(states,d):
    # Sparse, independent sum over full legal states.
    idx=tuple(i for i,x in enumerate(d) for _ in range(x))
    h=0
    for c in states:h^=1+sum(c[i] for i in idx)%3
    return h


def rooted(side,ports):
    ids=sorted(T.inspect(side,ports))
    to={e:i for i,e in enumerate(list(ports)+ids)}
    base=Return([tuple(to[e] for e in t) for t in (*side,ports)])
    groups={p:[] for p in product(THREE,repeat=3)}
    for c in tait(base):groups[c[:3]].append(c[3:])
    return ids,groups


def classify(d,states):
    q=raw(states[PORTS],d)
    return (sum(d)%3,q-1) if q else None


def cube_chart():
    f,g,p=T.make('cube','cube')
    edges,groups=rooted(f,p)
    check(len(edges)==9 and len(groups[p])==4,'cube extensions')
    count=Counter()
    best={}
    for d in product(THREE,repeat=len(edges)):
        key=classify(d,groups)
        for u in ORDERS:
            check(raw(groups[u],d)==T.response(key,u),'six coordinates')
        count[key]+=1
        if key not in best or sum(d)<sum(best[key]):best[key]=d
    check(len(best)==10 and count[None]==5103 and
          all(count[r,j]==1620 for r in THREE for j in THREE),'all modes on the same graph')
    states=list(tait(Return(f+g)))
    check(len(states)==96,'double cube')
    trial=0
    # Use an actual representative of every mode on each side.
    for x,r in best.items():
        for y,s in best.items():
            for h in product(THREE,repeat=3):
                check(raw(states,h+r+s)==T.signal(x,y,h),'glue')
                trial+=1
    print('cube modes',len(best),'profiles',dict(count),'costs',{t:sum(v) for t,v in best.items()})
    print('direct joins',trial,len(states))
    return best


def min_profile(side,ports,k):
    ids,ph=rooted(side,ports)
    for j in range(k):
        check(not any(raw(ph[ports],tag(len(ids),x)) for x in positions(len(ids),j)),'lower bound')
    choices=defaultdict(list)
    for x in positions(len(ids),k):
        q=raw(ph[ports],tag(len(ids),x))
        if q:choices[q-1].append(tuple(ids[i] for i in x))
    return choices


def ticket_ids(x):return tuple(i for i,t in enumerate(x['dots']) for _ in range(t))


def demo(direct_check=True):
    f,g,p=T.make('cube','dodecahedron')
    f,g=T.layout(f,p),T.layout(g,p)
    x=T.solve(f,g,p)
    check((x['first_only'],x['cost'],x['selected'])==(6,3,(1,0)),'tie')
    left,right=x['left']['tickets'],x['right']['tickets']
    A,B=min_profile(f,p,1),min_profile(g,p,2)
    check([len(A[k]) for k in THREE]==[3]*3 and [len(B[k]) for k in THREE]==[64]*3,'min phases')
    check([ticket_ids(t) for t in left+right]==[(11,),(10,),(32,37),(20,35)],'edge names')
    states=list(tait(Return(f+g)))
    check(len(states)==240 and len(x['dots'])==39,'sizes')
    check(raw(states,x['dots'])==1,'corrected')
    check(raw(states,tag(39,(11,32,37)))==0,'first fails without repair')
    check(raw(states,tag(39,(0,0,1,11,32,37)))==1,'repair')
    if direct_check:
        hist=Counter()
        for k in range(4):
            for word in positions(39,k):
                value=raw(states,tag(39,word))
                byside=tuple(i for i in word if 3<=i<12),tuple(i for i in word if i>=12)
                u,v=byside
                predicted=any(u in a and v in b and (j+t)%3!=0 for j,a in A.items() for t,b in B.items())
                check(value==int(predicted),'every low-cost word')
                hist[k,value]+=1
        check(sum(hist.values())==1+39+comb(40,2)+comb(41,3)-39 and hist[3,1]==1152,'count')
        print('all cheap global words',dict(hist))
    print('demo',x['first_only'],x['cost'],len(states),x['left']['stats'],x['right']['stats'])
    return f,g,p,x,A,B


def trials(full):
    m=0
    names=['theta','tetrahedron','cube','pentagon_prism','K33_nonplanar','Petersen_nonplanar','bridge']
    pairs=[(a,b) for a in names for b in names] if full else [(a,'theta') for a in names]
    for a,b in pairs:
        for o in ORDERS if full else [PORTS,(1,0,2)]:
            f,g,p=T.make(a,b,o)
            f,g=T.layout(f,p),T.layout(g,p)
            t=T.solve(f,g,p)
            states=list(tait(Return(f+g)))
            check((t['dots'] is not None)==bool(states),'existence')
            if states:check(direct(states,t['dots'])==1,'raw full reading')
            if a=='theta' or b=='theta' or (a==b=='cube' and o==PORTS):
                h=branch.solve(branch.narrow(f+g))
                check(h['cost']==t['cost'],'ordinary solver')
            if a==b=='tetrahedron' and o==PORTS:
                expected=min(sum(d) for d in product(THREE,repeat=9) if direct(states,d))
                check(t['cost']==expected,'brute prism')
            m+=1
    print('independent joins',m)


def run_lean(full):
    folder=Path(__file__).resolve().parent.parent/'Lean'
    chunks=['import FifteenTripleSolve','namespace Xinghan.Marked.Triple',
            'def takeAnswer (m : Nat) (f g : List (Star Nat)) (v : Star Nat) : List Nat :=',
            '  match cutSolve f g v with',
            '  | none => [9]',
            '  | some d => (List.range m).map (fun i => dots (d i))']
    items=[('theta','theta'),('tetrahedron','tetrahedron'),('cube','theta'),
           ('cube','cube'),('Petersen_nonplanar','tetrahedron'),('theta','bridge')]
    if full:items.append(('cube','dodecahedron'))
    target=[]
    for a,b in items:
        f,g,p=T.make(a,b)
        f,g=T.layout(f,p),T.layout(g,p)
        ans=T.solve(f,g,p)
        target.append([9] if not ans['dots'] else list(ans['dots']))
        chunks.append('#eval takeAnswer '+str(T.validate(f,g,p))+' '+repr(list(f))+' '+repr(list(g))+' '+repr(p))
    cmd=subprocess.run(['lean','-j','2','--stdin'],cwd=folder,encoding='utf8',
        input='\n'.join(chunks)+'\n',stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
        env=dict(os.environ,LEAN_PATH=str(folder/'.lake'/'build'/'lib'/'lean')))
    if cmd.returncode:raise ValueError(cmd.stdout)
    values=json.loads('['+cmd.stdout.replace(']\n[','],[')+']')
    check(values==target,'Lean tag mismatch '+repr((values,target)))
    print('Lean cutSolve exact tags',len(target))


def negatives():
    a,b,p=T.make()
    for z in [(a,a,p),(a,b,(0,1,1)),(a,b[:-1],p),(a,b,(0,1,11))]:
        try:T.solve(*z)
        except ValueError:pass
        else:raise AssertionError('bad graph accepted')
    loops=[(0,3,3),(1,4,4),(2,5,5)]
    check(T.solve(loops,[p],p)['dots'] is None,'loop')


if __name__=='__main__':
    par=argparse.ArgumentParser()
    par.add_argument('--lean',action='store_true')
    par.add_argument('--full',action='store_true')
    par.add_argument('--long-lean',action='store_true',help='also run cutSolve on the 39-edge example in Lean')
    args=par.parse_args()
    negatives()
    if args.full:cube_chart()
    trials(args.full)
    demo(args.full)
    if args.lean or args.long_lean:run_lean(args.long_lean)
    print('PASS triple cuts and two-ticket minima')
