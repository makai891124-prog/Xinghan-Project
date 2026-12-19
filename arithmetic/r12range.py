"""Sufficient 8-row certificates in bulk. Each bit is one multiple of 4.
Final exact pass for centers missed by the sufficient test, including powers.
Requires numpy. All arithmetic governing coverage is integral."""
import json,sys
from math import isqrt,prod
from bisect import bisect_left,bisect_right
from itertools import combinations
import numpy as np

def sieve(H):
    a=np.ones(H+1,dtype=np.bool_);a[:2]=False
    for p in range(2,isqrt(H)+1):
        if a[p]:a[p*p::p]=False
    return a
def crt(N):
    u=round(N**(1/3))
    while u**3>N:u-=1
    while (u+1)**3<=N:u+=1
    return u
def exact(N,a,small):
    qlist=[q for q in small if q**3<=N and N%q!=0]
    viable=[]
    for x,y,z in combinations(qlist,3):
        if (x*y)**2>N and N<=3*x*y*z<=2*N and a[N-x*y*z]:
            viable.append((x,y,z))
    if len(viable)<2:return False
    # Enumerate m in N-p=q*m.
    # m can be any integer with no small prime factor distinct from q.
    singles={}
    def count(q):
        if q in singles:return singles[q]
        t=0
        for m in range((N+3*q-1)//(3*q),2*N//(3*q)+1):
            if a[N-q*m] and all(m%r!=0 or r==q for r in small if r**3<=N):
                t+=1
                if t>=2:break
        singles[q]=t
        return t
    old=[]
    for tri in viable:
        if all(count(x) for x in tri):
            scarce={x for x in tri if count(x)==1}
            if any(not s&scarce for s in old):return True
            old.append(scarce)
    return False
def run(hi=10**9):
    assert hi%4==0 and hi>=100000
    a=sieve(hi)
    ps=list(map(int,np.flatnonzero(a[:2*crt(hi)**2+1000])))
    small=ps[:bisect_right(ps,crt(hi))]
    packed={i:np.packbits(a[i::4],bitorder='little').tobytes() for i in (1,3)}
    L=22028; total=fast=slow=0; misses=[];old=0;first=None;blocks=0;worst=0
    while L<=hi:
        H=min(hi,L+4*(L//200))
        n=(H-L)//4+1;M=(1<<n)-1
        ax=small[:bisect_right(small,crt(L))]
        def mask(t):
            assert H<=3*t<=2*L and t%2
            u=(L-t)//4
            data=packed[(-t)%4][u//8:(u+n+7)//8]
            return (int.from_bytes(data,'little')>>(u%8))&M
        singles={}
        def witness(q):
            if q not in singles:
                one=two=0
                start=bisect_left(ps,max(crt(H)+1,(H+3*q-1)//(3*q)))
                end=min(start+350,bisect_right(ps,2*L//(3*q)))
                for v in ps[start:end]:
                    B=mask(q*v)
                    two|=B&one;one|=B
                    if two==M:break
                singles[q]=two
            return singles[q]
        one=two=0;attempts=0
        # Rotate the axes, avoiding long runs through triples sharing one divisor.
        # The shortlist is a sufficient test. It never excludes a center finally.
        ts=[(x,y,z) for x,y,z in combinations(ax,3) if
            (x*y)**2>H and H<=3*x*y*z<=2*L]
        ts.sort(key=lambda t:(t[0]*73856093 ^ t[1]*19349663 ^ t[2]*83492791))
        for x,y,z in ts:
            b=mask(x*y*z)&witness(x)&witness(y)&witness(z)
            two|=one&b;one|=b;attempts+=1
            if two==M:break
        worst=max(worst,attempts)
        lost=M^two
        while lost:
            k=(lost&-lost).bit_length()-1
            N=L+4*k
            if exact(N,a,small):slow+=1
            else:misses.append(N)
            lost&=lost-1
        total+=n;fast+=two.bit_count();blocks+=1
        L=H+4
    assert total==fast+slow+len(misses)==(hi-22028)//4+1
    old=sum(n<=100000 for n in misses)
    missing=set(misses)
    first=next(n for n in range(22028,hi+1,4) if n not in missing)
    result=dict(lo=22028,hi=hi,step=4,centers=total,blocks=blocks,max_triples_tried=worst,
        fast=fast,slow_success=slow,eight=fast+slow,first_eight=first,
        old_eight=19494-old,old_missed=old,misses=len(misses),last_miss=max(misses,default=None))
    return result,misses
if __name__=='__main__':
    from pathlib import Path
    if not __debug__:raise RuntimeError()
    out,miss=run(*(map(int,sys.argv[1:])))
    print(json.dumps(out,indent=2))
    Path(__file__).with_name('r12miss.txt').write_text(''.join(str(n)+'\n' for n in miss),encoding='ascii')

