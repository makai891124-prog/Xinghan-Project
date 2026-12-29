"""Independent checks for the two directions of diamond.py and the lowest cost."""
from __future__ import annotations
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
import os
from random import Random
import subprocess

from branch import diamonds, solve
from check_probe import tait
import diamond as D
from foam import check
from needle import evaluate
from probe import Return


def full(m):
    # Direct sum of the individual states, independent of the signs and encoder.
    states=list(tait(Return(diamonds(m))))
    check(len(states)==3*2**m,'state count')
    half=3*m
    words=list(product(range(3),repeat=half))
    def side(k):
        return [[sum(x*y for x,y in zip(c[k:k+half],r))%3 for c in states] for r in words]
    left,right=side(0),side(half)
    seen=bytearray(D.size(m))
    bycost=[0]*(12*m+1)
    for a,x in zip(words,left):
        for b,y in zip(words,right):
            z=0
            for i,j in zip(x,y):z^=1+(i+j)%3
            d=a+b
            check(z==D.score(d),'sign test')
            if z:
                bycost[sum(d)]+=1
                v=D.rank(d)
                check(0<=v<len(seen) and not seen[v] and D.unrank(m,v)==d,'inverse')
                seen[v]=1
    check(all(seen) and tuple(bycost)==D.spectrum(m),'exact image and histogram')
    print('direct',m,len(words)**2,len(states),sum(bycost),bycost)


def lean():
    folder=Path(__file__).resolve().parent.parent/'Lean'
    chunks=['import FifteenDiamondAll','namespace Xinghan.Marked.Diamond',
        'open Side',
        'def fmt (s : List Edge) (d : Edge → P) := s.map (fun e => dots (d e))']
    out=[]
    for m in [1,2,3,4,7,20]:
        ids=[str(pair) for pair in range(6*m)]
        for i in range(m):
            for j,a in zip(D.layout(m,i),('A','B','C','D','Side.Z','port')):
                ids[j]=f'({i},{a})'
        chunks.append('def grid'+str(m)+' : List Edge := ['+','.join(ids)+']')
        def tag(f,d):
            chunks.append(f'#eval fmt grid{m} ({f})')
            out.append(list(d))
        tag('mark '+str(m),D.minimum(m))
        for q in [0,D.size(m)//7,D.size(m)-1]:
            # Build the code independently from the radix digits, not the decoded word.
            def trits(n,k):
                return [('.z','.a','.b')[(n//3**(k-1-j))%3] for j in range(k)]
            n,f=divmod(q,3**(5*m-1))
            a=trits(f,5*m-1)
            fields=[['true' if bit=='0' else 'false' for bit in format(n,'0'+str(m)+'b')]]
            fields.extend(a[k:4*m:4] for k in range(4))
            fields.append(a[4*m:])
            args=['(fun i => (['+','.join(u)+'] : List '+('Bool' if j==0 else 'P')+').getD i.val '+
                  ('false' if j==0 else '.z')+')' for j,u in enumerate(fields)]
            tag(f'@encode {m-1} ⟨'+','.join(args)+'⟩',D.unrank(m,q))
    cmd=subprocess.run(['lean','-j','2','--stdin'],cwd=folder,encoding='utf8',
        input='\n'.join(chunks)+'\n',stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
        env=dict(os.environ,LEAN_PATH=str(folder/'.lake'/'build'/'lib'/'lean')))
    if cmd.returncode:raise ValueError(cmd.stdout)
    check(json.loads('['+cmd.stdout.replace(']\n[','],[')+']')==out,'Lean labels')
    print('Lean words',len(out))


def main(big,with_lean):
    c=Counter(sum(d) for d in product(range(3),repeat=6) if all(D.signs(d)))
    check(tuple(c[k] for k in range(13))==D.LOCAL and sum(c.values())==486,'block')
    full(1)
    if big:full(2)
    rng=Random(30719)
    for m in range(1,31):
        p=D.spectrum(m)
        k=next(i for i,v in enumerate(p) if v)
        check(sum(p)==D.size(m) and p==p[::-1],'symmetry')
        check(p[k]==D.how_many_minima(m) and k==m+(-m)%3,'minimum multiplicity')
        s=diamonds(m)
        t=D.minimum(m)
        check(max(t)==1 and sum(t)==k==solve(s)['cost'] and evaluate(s,t)==1,'lowest')
        for _ in range(5):
            v=rng.randrange(D.size(m))
            d=D.unrank(m,v)
            check(D.rank(d)==v and evaluate(s,d)==1,'random word')
            for h in (1,2):
                w=list(d)
                j=rng.randrange(6*m)
                w[j]=(w[j]+h)%3
                check(D.score(w)==evaluate(s,w)==0,'change one')
            f=list(d)
            a,_,_,_,z,_=D.layout(m,rng.randrange(m))
            f[a]=(f[a]-D.signs(d)[(6*m-6-a)//6])%3
            f[z]=(f[z]+sum(d)-sum(f))%3
            check(sum(f)%3==0 and D.score(f)==evaluate(s,f)==0,'fail locally')
    if big:
        for m in [1001,10001]:
            t=D.minimum(m)
            check(evaluate(diamonds(m),t)==1 and D.encode(*D.decode(t))==t,'long')
            print('long',m,len(t),sum(t))
    if with_lean:lean()
    print('PASS diamond signs, spectrum, minimum and indexing')


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--full',action='store_true')
    p.add_argument('--lean',action='store_true')
    a=p.parse_args()
    main(a.full,a.lean)
