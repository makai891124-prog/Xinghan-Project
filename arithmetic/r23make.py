"""Produce exact fits for the subset with no prime factor 2,3,5. Requires python-flint."""
from r22solve import sol,D,isqrt,Counter,bisect_left,bisect_right
import json
def make():
    primes=[]
    flags=[True]*66668
    for p in range(2,len(flags)):
        if flags[p]:
            primes.append(p)
            for j in range(p*p,len(flags),p):flags[j]=False
    prod=[1]*66668
    pending=[p for p in primes if 7<=p<=46]
    units={1:[1]}
    with (D/'r23rough.jsonl').open('w',encoding='ascii',newline='\n') as out:
        for n in range(22028,100001,4):
            while pending and pending[0]**3<=n:
                q=pending.pop(0)
                for j in range(q,len(prod),q):prod[j]*=q
            C=Counter(prod[n-p] for p in primes[bisect_left(primes,(n+2)//3):bisect_right(primes,2*n//3)] if (n-p)%3 and (n-p)%5)
            C.pop(1,None)
            for t in C:
                if t not in units:units[t]=[d for d in range(1,317) if t%d==0]
            cols=sorted({d for t in C for d in units[t] if d*d<=n})
            mp={d:i for i,d in enumerate(cols)}
            H=[[0]*len(cols) for _ in cols]
            for t,count in C.items():
                r=[mp[d] for d in units[t] if d in mp]
                for i in r:
                    for j in r:H[i][j]+=count
            w=sol(H,list(range(1,len(cols))))
            out.write(json.dumps([n,sum(C.values()),w],separators=(',',':'))+'\n')
            if n%20000==0:print(n,flush=True)
if __name__=='__main__':make()
