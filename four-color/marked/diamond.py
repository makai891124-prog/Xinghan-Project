"""Optimal markings, exact spectrum and indexing of all nonzero GF(4) readings.

m >= 1 copies of K4 minus one edge on a ring. Edge IDs agree with
branch.diamonds. No graph search or supplied Tait coloring is needed.
"""
from __future__ import annotations
import argparse
import json
from math import comb

from foam import check


def size(m):
    check(type(m) is int and m > 0, 'positive number of diamonds')
    return (486**m)//3


def layout(m, i):
    """Lean block i sees A,B,C,D,Z and its incoming port. increasing i runs right to left."""
    check(type(m) is int and m > 0 and type(i) is int and 0 <= i < m, 'block')
    a=6*(m-1-i)
    return (a,a+1,a+2,a+3,a+4,(a-1)%(6*m))


def minimum(m):
    check(type(m) is int and m > 0, 'positive number of diamonds')
    d=[0]*(6*m)
    for i in range(m):
        d[6*i]=1
    for j in layout(m,0)[4:4+(-m)%3]:
        d[j]=1
    return tuple(d)


def check_marks(d):
    m=len(d)//6
    check(m and len(d)==6*m and all(type(x) is int and 0<=x<=2 for x in d), 'dot counts')
    return m


def signs(d):
    m=check_marks(d)
    return tuple((d[a]-d[b]-d[c]+d[z])%3 for a,b,c,z,_,_ in
                 (layout(m,i) for i in range(m)))


def score(d):
    return int(all(signs(d)) and sum(d)%3==0)


def decode(d):
    """Order of the free trits is B,C,D,Z per block, then port 1..m-1."""
    s=signs(d)
    check(all(s) and sum(d)%3==0, 'dark reading')
    m=len(s)
    f=[d[e] for i in range(m) for e in layout(m,i)[1:5]]
    f.extend(d[layout(m,i)[5]] for i in range(1,m))
    return s,tuple(f)


def encode(s,f):
    m=len(s)
    check(m and all(type(x) is int and x in (1,2) for x in s),'directions')
    check(len(f)==5*m-1 and all(type(x) is int and 0<=x<=2 for x in f),'trits')
    d=[0]*(6*m)
    for i,t in enumerate(s):
        a,b,c,e,z,p=layout(m,i)
        d[b],d[c],d[e],d[z]=f[4*i:4*i+4]
        d[a]=(t+d[b]+d[c]-d[e])%3
        if i:d[p]=f[4*m+i-1]
    d[layout(m,0)[5]]=(-sum(d))%3
    return tuple(d)


def rank(d):
    s,f=decode(d)
    v=0
    for t in s:v=2*v+t-1
    for x in f:v=3*v+x
    return v


def unrank(m,v):
    check(type(v) is int and 0<=v<size(m),'zero-based rank')
    f=[]
    for _ in range(5*m-1):
        v,x=divmod(v,3)
        f.append(x)
    s=[]
    for _ in range(m):
        v,t=divmod(v,2)
        s.append(t+1)
    return encode(s[::-1],f[::-1])


# Coefficient of T^k counts one locally surviving 6-edge assignment of cost k.
# Entries with global cost not divisible by three are removed AFTER combining blocks.
LOCAL=(0,4,14,36,60,84,90,84,60,36,14,4,0)


def spectrum(m):
    check(type(m) is int and m>0,'positive number of diamonds')
    f=[1]
    for _ in range(m):
        g=[0]*(len(f)+12)
        for k,x in enumerate(f):
            if x:
                for j,y in enumerate(LOCAL):
                    g[k+j]+=x*y
        f=g
    return tuple(x if i%3==0 else 0 for i,x in enumerate(f))


def how_many_minima(m):
    check(type(m) is int and m>0,'positive number of diamonds')
    p=(-m)%3
    if p==0:return 4**m
    if p==1:return m*LOCAL[2]*4**(m-1)
    return m*LOCAL[3]*4**(m-1)+(comb(m,2)*LOCAL[2]**2*4**(m-2) if m>=2 else 0)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('m',type=int)
    g=p.add_mutually_exclusive_group()
    g.add_argument('--index',type=lambda s:int(s,0),help='zero-based position, decimal or 0x...')
    g.add_argument('--dots',help='string in Python edge order')
    p.add_argument('--spectrum',action='store_true',help='full histogram, quadratic arithmetic count')
    p.add_argument('--short',action='store_true',help='omit long dot word and counts')
    args=p.parse_args()
    m=args.m
    check(m>0,'positive number of diamonds')
    if args.dots is not None:
        d=tuple(map(int,args.dots))
        check(len(d)==6*m,'length')
    elif args.index is not None:d=unrank(m,args.index)
    else:d=minimum(m)
    result=dict(m=m,cost=sum(d),reading=score(d),min_cost=m+(-m)%3)
    def exact(v):return v if v.bit_length()<2000 else hex(v)
    if not args.short:
        result.update(dots=''.join(map(str,d)),signs=signs(d),
                      rank=exact(rank(d)) if result['reading'] else None,
                      bright=exact(size(m)),minima=exact(how_many_minima(m)))
    if args.spectrum:result['histogram']=list(map(exact,spectrum(m)))
    print(json.dumps(result,separators=(',',':')))


if __name__=='__main__':main()
