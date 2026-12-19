"""Exact bounded per-row witnesses. Input = window integers.
Outputs = signed multiplicities per row (one coefficient per label radical).
No rational arithmetic, optimizer, or generator imports.
"""
import json
from math import isqrt, lcm
from collections import Counter
from pathlib import Path
from bisect import bisect_left,bisect_right

def check():
    if not __debug__: raise RuntimeError('enable assertions')
    rows=range(22028,100001,4)
    primes=[]
    for n in range(2,100001):
        for p in primes:
            if p*p>n:
                primes.append(n)
                break
            if n%p==0:break
        else: primes.append(n)
    rad=[1]*100001
    size=[0]*100001
    step=0
    out=[]
    for n in rows:
        while primes[step]**3<=n:
            p=primes[step]
            for y in range(p,100001,p):
                rad[y]*=p
                size[y]+=1
            step+=1
        H=Counter(rad[n-p] for p in primes[bisect_left(primes,(n+2)//3):bisect_right(primes,2*n//3)])
        for budget in (1,2):
            available=Counter({a:budget*v for a,v in H.items()})
            sel=Counter()
            charges=Counter()
            cnt=sq=0
            for k in (2,3):
                for d in sorted(H):
                    if size[d]!=k or d*d<=n:continue
                    faces=[a for a in range(2,d+1) if d%a==0]
                    cap=min(available[a] for a in faces)
                    for _ in range(cap):
                        sel[d]+=1
                        for a in faces:
                            available[a]-=1
                            charges[a]+=(-1)**size[a]
                            sq+=1 if abs(charges[a])<=H[a] else 3
                        cnt+=1
                        if cnt*cnt>=2*sq:break
                    if cnt*cnt>=2*sq and cnt:break
                if cnt*cnt>=2*sq and cnt:break
            if cnt>0 and cnt*cnt>=2*sq:break
        assert all(abs(v)<=budget*H[a] for a,v in charges.items())
        for d in range(2,isqrt(n)+1):
            assert sum(v for a,v in charges.items() if a%d==0)==0
        assert sum(charges.values())==-cnt and cnt*cnt>=2*sq>0
        allocations=[]
        for a,v in sorted(charges.items()):
            two=max(0,abs(v)-H[a])
            one=abs(v)-2*two
            assert 0<=one and 0<=two and one+two<=H[a]
            sign=1 if v>0 else -1
            assert sign*(one+2*two)==v
            allocations.append([a,H[a],sign,one,two])
        assert sum(a[3]+4*a[4] for a in allocations)==sq
        if budget==2:
            # Witness for the unit-use impossibility theorem in ReuseLimit.
            residual={a:1-size[a]+sum(1 for d in range(2,isqrt(n)+1) if size[d]==2 and d==rad[d] and a%d==0) for a in H if a>1}
            assert n==23460 and set(residual.values())=={0,-1}
            assert sum(H[a] for a in residual if residual[a]==-1)==5
            assert {a:H[a] for a in residual if residual[a]==-1}=={209:2,247:3}
        out.append([n,budget,-cnt,sq,sorted(sel.items()),allocations])
    return dict(columns=['N','max_use','sum','sum_sq','[product, copies]','[radical,count,sign,number of ones,number of twos]'],rows=out)
if __name__=='__main__': print(json.dumps(check(),separators=(',',':')))
