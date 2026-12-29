"""Independent first-hit histograms, integer decoder identities and mutations."""
from __future__ import annotations
from collections import Counter
import argparse
import json
import os
from pathlib import Path
import random
import subprocess

import census as C
import fare
from foam import check


def physical():
    freq=Counter(tuple(map(int,fare.fingerprint(i)))for i in fare.SHEETS)
    check(set(freq)==set(C.WORDS) and len(freq)==31 and sum(freq.values())==81,
          '31 raw words')
    return [freq[w] for w in C.WORDS]


def raw(counts,l):
    first=[0]*5
    for i,w in enumerate(C.WORDS):
        k=next((k for k,e in enumerate(l)if w[e]),None)
        check(k is not None,'never lights')
        first[k]+=counts[i]
    return [sum(first[k:]) for k in range(5)]


def matrix():
    """Rebuild columns from first-hit bins, without a matrix inversion."""
    N=physical()
    check([sum(raw(N,l))for l in C.ORDERS]==[143]*8+[149],'real cost')
    check([i for i,n in enumerate(N,1)if n==6]==[11,13,19,21],'four special words')
    cols=[]
    for i in range(31):
        h=[int(i==j)for j in range(31)]
        vec=[1]+[s for l in C.ORDERS for s in raw(h,l)[1:]]
        cols.append(vec)
    for scale in (2,1):
        B=C.weights(scale)
        check(len(B)==31 and all(len(c)==(33 if scale==2 else 37)for c in B),'weights shape')
        for i,b in enumerate(B):
            for j,v in enumerate(cols):
                check(sum(q*t for q,t in zip(b,v[:len(b)],strict=True))==scale*(i==j),'left inverse')
            if scale==1:check(b[33]==b[35]==b[36]==0,'only extra count used')
    check([(i,c[34]) for i,c in enumerate(C.weights(1),1) if c[34]]==
          [(11,-1),(13,1),(19,-1),(21,1)],'four affected groups')
    return N


def test(N):
    a,b=C.examples()
    check(C.sample(a,2)==C.sample(b,2) and C.sample(a,2,True)!=C.sample(b,2,True),'ambiguity')
    rng=random.Random(364715)
    pops=[a,b,N,[0]*31]+[[int(i==j)for j in range(31)]for i in range(31)]
    pops.extend([rng.randrange(10**80)for _ in range(31)]for _ in range(12))
    cases=0
    for X in pops:
        ref=[raw(X,l)for l in C.ORDERS]
        for d in (0,1,2,3,4,5,6,8,9,127,254,10**51,10**55+1):
            m=lambda x:x%d if d else x
            y=list(map(m,X))
            z=[m(x+(d//2)*r)for x,r in zip(y,a,strict=True)]
            for extra in (False,True):
                h=dict(modulus=d,total=m(sum(X)),still=[list(map(m,l[1:])) for l in ref[:8]])
                if extra:h['extra']=m(ref[8][2])
                check(h==C.sample(X,d,extra),'real histogram')
                vals=C.decode(h)
                expected=[y,z]if d and d%2==0 and not extra else [y]
                check(sorted(vals)==sorted(expected),'wrong inverse')
                cases+=1
    def one(i):return [int(i==j)for j in range(1,32)]
    def lights(i):
        return [sum(raw(one(i),l))for l in C.ORDERS]
    check(lights(5)[:4]+lights(25)[4:]==lights(21)==[1,2,1,1,1,1,1,1,1],'change of card')
    mixture=C.sample(one(25),0,True)
    mixture['still'][:4]=C.sample(one(5))['still'][:4]
    check(C.decode(mixture)==[one(21)],'perfect but unreal record')
    base=C.sample(a)
    check(not C.decode({**base,'extra':2}),'bad extra')
    check(not C.decode({**base,'total':0}),'inconsistent total')
    for z in ({'modulus':-1},{'total':True},{'still':[[1]*4]*7},
              {'extra':-1},{'who':3},{'modulus':2}):
        try:C.decode({**base,**z})
        except ValueError:continue
        raise ValueError('unsafe record passed')
    print('checked',cases,'decodings, rejected 8 incompatible or invalid records')


def kernel():
    folder=Path(__file__).resolve().parents[1]/'Lean'
    src="""import FifteenCensusTwins
open Xinghan.Marked.Listen.Hear.Census
open Xinghan.Marked.Listen.Hear.Faces
example : Cheapest 2 nine 1293 := joint_prices.2.2 _ (by decide) rfl
example : Cheapest 0 eight 1144 := joint_prices.1
example (X : Crowd) : Agree 2 eight X (plus X fourMasks) :=
  (at_most_one_bit X).1
#eval nine.map fun l => l.map loc
#eval (List.range 31).map fun i => (List.range 12).map fun k => ((rim k).read (faceAt i)).toNat
#eval firstWeights
#eval extraWeights
#eval nine.map compute
"""
    z=subprocess.run(['lean','-j','2','--stdin'],cwd=folder,input=src,encoding='utf8',
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
        env=dict(os.environ,LEAN_PATH=str(folder/'.lake'/'build'/'lib'/'lean')))
    check(z.returncode==0,z.stdout[:480])
    decoder=json.JSONDecoder()
    values=z.stdout.strip()
    for expected in [C.ORDERS,list(map(list,C.WORDS)),C.weights(2),C.weights(1),[143]*8+[149]]:
        v,pos=decoder.raw_decode(values)
        check(v==expected,'Lean differs from rational elimination')
        values=values[pos:].strip()
    check(not values,'trailing output')
    print('Lean agrees with words, schedules, both decoder matrices and all 9 prices')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',action='store_true')
    args=p.parse_args()
    n=matrix()
    test(n)
    if args.lean:kernel()
    print('PASS anonymous first-light recovery, exact and modular')


if __name__=='__main__':main()
