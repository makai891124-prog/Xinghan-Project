"""Deterministic finite old-column and first-gap tests, standard library."""
from pathlib import Path
import math,json,sys
def stats(R=20000):
    if not __debug__:raise RuntimeError('No -O')
    sieve=bytearray([1])*(2*R+1)
    sieve[0]=sieve[1]=0
    for i in range(2,math.isqrt(2*R)+1):
        if sieve[i]:sieve[i*i::i]=bytes(len(sieve[i*i::i]))
    primes=[i for i,p in enumerate(sieve) if p and i>2]
    first={};par={}
    def root(t):
        while par[t]!=t:
            par[t]=par[par[t]]
            t=par[t]
        return t
    new=[];meet=[];none=[];nempty=[];rowmiss=[]
    pairs=0;reuse=0;rough=[];excess=0
    for r in range(3,R+1):
        sub=[];old=set();Q=[]
        for p in primes:
            if p>r:break
            if sieve[2*r-p]:
                x=r-p
                Q.append(p)
                if x in first:
                    assert first[x]<r and (first[x]-r)%2==0
                    old.add(root(first[x]))
                else:sub.append(x);first[x]=r
        if not Q:nempty.append(r)
        pairs+=len(Q)
        if old:
            b=min(old)
            if len(old)>1:meet.append((r,sorted(old)));excess+=len(old)-1
            for t in old:par[t]=b
            par[r]=b
        elif sub:new.append((r,sub));par[r]=r
        def ok(x,a):
            return (abs(2*x-a)>=3 and sieve[abs(2*x-a)])
        def local(x):return x<=2 or any(ok(x,q) for q in Q)
        for x in sub:
            if local(x):continue
            high=[2*r-p for p in Q if 2*r-p<r+x and ok(x,2*r-p)]
            if high:
                reuse+=1
                continue
            # Positive terms 2*x-a < r+x automatically. If x has no earlier
            # parent, a>2*x and a<r+x can never work.
            c=next(a for a in primes if a<=x and ok(x,a))
            none.append([x,r,c])
            if c>73:rough.append([x,r,c])
        if Q and not any(local(r-p) for p in Q):rowmiss.append(r)
    comps=set(root(i) for i in par)
    assert len(comps)+excess==len(new)
    return dict(through=R,rows=len(par),edges=pairs,seen=len(first),missing=nempty,starts=new,joins=meet,roots=sorted(comps),rowmiss=rowmiss,upper_only=reuse,external=len(none),worst=max(none,key=lambda x:x[2],default=None),ex=[v for v in none[:6]],over73=rough)
if __name__=='__main__':
    a=json.loads(json.dumps(stats()))
    path=Path(__file__).with_suffix('.json')
    if '--emit' in sys.argv:path.write_text(json.dumps(a,indent=1)+'\n',encoding='utf8')
    else:assert json.loads(path.read_bytes())==a
    print({k:v for k,v in a.items() if k!='over73'},len(a['over73']))

