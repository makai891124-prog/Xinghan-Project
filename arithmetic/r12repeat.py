"""Independent replay of the bulk eight-row successes.
Odd-only sieve, reverse block order and different bands and witnesses."""
from pathlib import Path
import numpy as np
from math import isqrt,prod
from bisect import bisect_left,bisect_right
from itertools import combinations
import json
def run(hi=10**9):
    # bit i in a is 2*i+1
    a=np.ones((hi+1)//2,dtype=np.bool_);a[0]=False
    for r in range(3,isqrt(hi)+1,2):
        if a[r//2]:a[r*r//2::r]=False
    data=[np.packbits(a[i::2],bitorder='little').tobytes() for i in [0,1]]
    primes=list(map(int,np.flatnonzero(a[:3*10**6])*2+1))
    small=[q for q in primes[:200] if q**3<=hi]
    missing=list(map(int,Path(__file__).with_name('r12miss.txt').read_text().split()))
    checked=0;slow=0;low=22028//4
    while low<=hi//4:
        high=min(low+low//33,hi//4)
        L=low*4;H=high*4
        w=high+1-low;mask=(1<<w)-1
        def free(z):
            assert H<=3*z<=2*L and z%2
            start=L-z
            j=start//4
            return (int.from_bytes(data[(start%4)//2][j//8:(j+w+7)//8],'little')>>(j%8))&mask
        F=mask
        for n in missing[bisect_left(missing,L):bisect_right(missing,H)]:F^=1<<(n//4-low)
        aa=[q for q in small if q**3<=L]
        if L>2000000:
            # Choose about 20 axes. Spread through the shell.
            aa=[q for q in aa if (100*q)**3>58**3*L and (100*q)**3<99**3*L]
            if len(aa)>22:aa=[aa[i*(len(aa)-1)//21] for i in range(22)]
        triples=[(x,y,z) for x,y,z in combinations(aa,3) if (x*y)**2>H and H<=3*x*y*z<=2*L]
        triples.sort(key=lambda T:sum(T)%53)
        S={};one=two=0
        def single(q):
            if q not in S:
                b=c=0
                v=bisect_right(primes,2*L//(3*q))
                for r in primes[max(v-52,0):v][::-1]:
                    if 3*q*r<H or r**3<=H:break
                    p=free(q*r)
                    c|=b&p;b|=p
                S[q]=c
            return S[q]
        for x,y,z in triples:
            m=free(x*y*z)&single(x)&single(y)&single(z)
            two|=m&one;one|=m
            if (two&F)==F:break
        assert (two|F)==F
        remain=F^two
        slow+=remain.bit_count()
        while remain:
            t=(remain&-remain).bit_length()-1;remain&=remain-1;N=L+4*t
            def species(q):
                c=0
                for r in range(((N+3*q-1)//(3*q))|1,2*N//(3*q)+1,2):
                    if a[(N-r*q)//2] and all(r%s or s==q for s in small if s**3<=N):
                        c+=1
                        if c==2:break
                return c
            valid=[]
            for x,y,z in combinations([q for q in small if q**3<=N and N%q],3):
                if (x*y)**2<=N or not N<=3*x*y*z<=2*N or not a[(N-x*y*z)//2]:continue
                count={q:species(q) for q in (x,y,z)}
                if min(count.values())==0:continue
                scarce={q for q in count if count[q]==1}
                if any(scarce.isdisjoint(T) for T in valid):break
                valid.append(scarce)
            else:raise ValueError(N)
        checked+=F.bit_count()
        low=high+1
    assert checked+len(missing)==hi//4-5506
    return dict(success=checked,fallback=slow)
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    print(json.dumps(run()))
