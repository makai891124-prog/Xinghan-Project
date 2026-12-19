"""Check all earlier true parents directly, using integer bit sets."""
from pathlib import Path
from math import isqrt
from collections import Counter
import sys,json
def test():
    if not __debug__:raise RuntimeError('No -O')
    R=5000
    prime=[p>=2 and all(p%q for q in range(2,isqrt(p)+1)) for p in range(2*R+1)]
    parents=[0]*(R+1)
    linked=[0]*(R+1)
    down=[True]*3+[False]*(R-2)
    hist=Counter()
    first={}
    biggest=[]
    pairs=0
    newkids=0
    kids=0
    alt=0
    for r in range(3,R+1):
        C=[x for x in range((r+1)%2,r-2,2) if prime[r-x] and prime[r+x]]
        assert C and all(down[x] for x in C)
        down[r]=True
        kids+=len(C)
        mask=sum(1<<x for x in C)
        t,i=min(((mask & ~linked[x]).bit_count(),x) for x in C)
        if r<350:
            assert (t,i)==min((sum(not parents[x]&parents[y] for y in C),x) for x in C)
        diff=mask & ~linked[i]
        d=[y for y in C if (diff>>y)&1]
        assert len(d)==t and all(not parents[i]&parents[y] for y in d)
        hist[t]+=1
        if not biggest or biggest[1]<t:biggest=[r,t,i,d,len(C)]
        first.setdefault(t,[r,i,d,len(C)])
        for x in C:
            if not parents[x]:newkids+=1
            linked[x]|=mask
            parents[x]|=1<<r
        if len(C)>1:
            pairs+=len(C)-1
            alt+=t-int(i in d)
    out=dict(R=R,rows=R-2,kids=kids,newkids=newkids,hist=sorted(hist.items()),first=first,biggest=biggest,
             distinct_comparisons=pairs,after=alt)
    out=json.loads(json.dumps(out))
    print(out)
    path=Path(__file__).with_suffix('.json')
    if '--emit' in sys.argv:path.write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    else:assert json.loads(path.read_bytes())==out
if __name__=='__main__':test()
