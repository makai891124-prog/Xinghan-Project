"""Find optimal unit-probe policies for arbitrary nonnegative integer frequencies.

A route for the light task is accompanied by a potential on all reachable
all-dark candidate sets. check_prior.py verifies it without the optimizer.
"""
from __future__ import annotations
import argparse
from functools import lru_cache
import json
from pathlib import Path

import faces as F
import listen as L
import mean as M


def id_key(i):
    return ''.join(map(str,F.answers(F.picture(L.back(i)))))


CELLS={}
for n in M.DECK:CELLS.setdefault(id_key(n),[]).append(n)
WORDS=tuple(sorted(CELLS))
FULL=(1<<len(WORDS))-1
OFF=[sum(1<<j for j,w in enumerate(WORDS)if w[e]=='0') for e in range(12)]


def valid(counts):
    if (set(counts)!=set(M.DECK) or any(type(k)is not int for k in counts)
        or any(type(w)is not int or w<0 for w in counts.values())):
        raise ValueError('provide a natural number for each of the 81 memory ids')


def cases():
    result={'each':dict.fromkeys(M.DECK,1),'none':dict.fromkeys(M.DECK,0)}
    result['words']=dict.fromkeys(M.DECK,0)
    for v in CELLS.values():result['words'][v[0]]=1
    for n in (8,14,137,140,143,152):
        row=result['each'].copy()
        row[n]+=20
        result['plus'+str(n)]=row
    row=result['each'].copy()
    row[137]+=60
    row[152]+=11
    row[158]+=11
    row[8]+=20
    result['mix']=row
    return result


def quiet_tree(w):
    """Pick four dark edges, then one bright, by joining separate parts only."""
    ids=list(range(6))
    picked=[]
    for e,b in enumerate(w):
        i,j=F.SIDES[e]
        a,c=ids[i],ids[j]
        if b=='0' and a!=c:
            ids=[a if z==c else z for z in ids]
            picked.append(e)
    if len(picked)!=4:return None
    return picked+[w.index('1')]


def solve(counts):
    valid(counts)
    weights=[sum(counts[i]for i in CELLS[w])for w in WORDS]
    N=sum(weights)
    budget={}
    @lru_cache(None)
    def act(u):
        if not u:
            budget['0']=0
            return 0,()
        cost=sum(n for j,n in enumerate(weights)if u>>j&1)
        value,tail=min((cost+act(v)[0],(e,)+act(v)[1])for e,mask in enumerate(OFF)if (v:=u&mask)!=u)
        budget[str(u)]=value
        return value,tail
    score,order=act(FULL)
    s,w,tree=min((-v,w,t) for w,v in zip(WORDS,weights)if (t:=quiet_tree(w))is not None)
    return dict(counts=[counts[i]for i in M.DECK],total=N,
        costs=[score,5*N+s,5*N],light=list(order),answers=tree,both=list(M.BOTH),
        early=CELLS[w],word=w,rebate=-s,potential=budget)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('case',nargs='?',choices=tuple(cases()),default='mix')
    cli.add_argument('--counts',type=Path,help='JSON array of counts in id order 2,5,...,242')
    cli.add_argument('--out',type=Path,help='exclusive output of certificate')
    args=cli.parse_args()
    counts=cases()[args.case]
    if args.counts is not None:
        raw=json.loads(args.counts.read_bytes())
        if not isinstance(raw,list):cli.error('a list is required')
        counts=dict(zip(M.DECK,raw,strict=True))
    result=solve(counts)
    for key in ['total','costs','light','answers','both','early','rebate']:
        print(key,result[key])
    print('bound rows',len(result['potential']))
    if args.out:
        with args.out.open('x',encoding='utf8') as f:json.dump(result,f,indent=2)
