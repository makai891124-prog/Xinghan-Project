"""Anonymous first-light rounds on the cube. Standard library, exact arithmetic.

Input order is nonconstant face code 1..31, not memory id. No access to
individual identities or hidden distributions is required for decode().
"""
from __future__ import annotations
import argparse
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path

import faces as F

ORDERS=[[7,2,5,0,8],
        [0,4,11,9,1],
        [3,1,10,8,0],
        [3,9,1,4,0],
        [5,2,4,10,0],
        [4,10,0,1,3],
        [8,0,6,7,1],
        [11,1,6,5,0],
        [11,4,9,0,1]]
EXTRA=(11,4)
WORDS=[F.answers((0,)+tuple(i>>j&1 for j in range(5)))for i in range(1,32)]


def shade(edges):
    return [int(not any(w[e]for e in edges))for w in WORDS]


def rows(routes):
    return [[1]*31]+[shade(l[:j])for l in routes for j in range(1,5)]


def dot(v,w):
    return sum(a*b for a,b in zip(v,w,strict=True))


def read(v,d=0):
    return v%d if d else v


def check(ok,reason):
    if not ok:raise ValueError(reason)


def matrix(target):
    """Explicit choice of rows. No search for a design at replay time."""
    M=rows(ORDERS)
    idx=[j for j in range(33)if j not in (1,9)]
    if target==1:
        idx.remove(17)
        idx.append(34)
    else:check(target==2,'unit or double')
    return [M[j]for j in idx],idx


def inverse(S):
    # Eliminate augmented columns over the rationals, tracking determinant.
    n=len(S)
    A=[[Fraction(x)for x in row]+[Fraction(i==j)for j in range(n)]
       for i,row in enumerate(S)]
    det=1
    for i in range(n):
        p=next((p for p in range(i,n)if A[p][i]),None)
        check(p is not None,'singular')
        if p!=i:
            det=-det
            A[p],A[i]=A[i],A[p]
        t=A[i][i]
        det*=t
        A[i]=[x/t for x in A[i]]
        for j,a in enumerate(A):
            if j!=i and a[i]:
                A[j]=[x-a[i]*y for x,y in zip(a,A[i],strict=True)]
    return det,[v[n:]for v in A]


@lru_cache(None)
def weights(target):
    S,idx=matrix(target)
    det,inv=inverse(S)
    check(abs(det)==target,'unexpected determinant')
    result=[[0]*(33 if target==2 else 37)for _ in inv]
    for out,v in zip(result,inv,strict=True):
        for j,z in zip(idx,v,strict=True):
            check((z*target).denominator==1,'fractional')
            out[j]=int(z*target)
    return result


def sample(counts,d=0,extra=False):
    check(type(d)is int and d>=0 and len(counts)==31 and
          all(type(i)is int and i>=0 for i in counts),'nonnegative integers')
    y=[read(dot(t,counts),d)for t in rows(ORDERS[:8])]
    a=dict(modulus=d,total=y[0],still=[y[j:j+4]for j in range(1,len(y),4)])
    if extra:a['extra']=read(dot(shade(EXTRA),counts),d)
    return a


def decode(obj):
    """All compatible residue vectors. d=0 means nonnegative exact counts."""
    check(type(obj)is dict and set(obj)in (
        {'modulus','total','still'},{'modulus','total','still','extra'}),'record fields')
    d=obj['modulus']
    check(type(d)is int and d>=0,'modulus')
    st=obj['still']
    check(type(st)is list and len(st)==8 and all(type(x)is list and len(x)==4 for x in st),'8 x 4 rows')
    y=[obj['total']]+[z for r in st for z in r]
    check(all(type(i)is int and i>=0 and (not d or i<d) for i in
              y+([obj['extra']]if 'extra'in obj else [])),'count range')
    twice=[dot(c,y)for c in weights(2)]
    double_extra=read(dot(shade(EXTRA),twice),d)
    if 'extra'in obj:
        candidates=[obj['extra']]
    elif d%2:
        candidates=[(double_extra*((d+1)//2))%d]
    elif double_extra%2:
        return []
    else:
        candidates=[double_extra//2]
        if d:candidates.append((double_extra+d)//2)
    out=[]
    for k in candidates:
        # Unused slots in the ninth round have zero coefficients.
        ans=[read(dot(c,y+[0,k,0,0]),d)for c in weights(1)]
        if min(ans)>=0 and sample(ans,d,'extra'in obj)==obj:out.append(ans)
    return out


def examples():
    a=[int(i in (11,13,19,21))for i in range(1,32)]
    b=[4*int(i==11)for i in range(1,32)]
    return a,b


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('record',nargs='?',type=Path,help='anonymous JSON exported by census.html')
    args=cli.parse_args()
    if args.record:
        values=decode(json.loads(args.record.read_bytes()))
        print(json.dumps(values))
        if not values:raise SystemExit('inconsistent record')
    else:
        for name,x in zip(('A','B'),examples(),strict=True):
            for d in (0,2,3,4):
                rec=sample(x,d)
                print(name,'mod',d,'solutions',len(decode(rec)), 'after one extra count',
                      len(decode(sample(x,d,True))))
        print('first 8 + total give a minor with determinant',inverse(matrix(2)[0])[0])
        print('with one new measurement the determinant is',inverse(matrix(1)[0])[0])


if __name__=='__main__':main()
