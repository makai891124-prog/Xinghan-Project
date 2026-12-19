"""Optional certificate generator. Requires python-flint 0.9.0. The checker does not."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D/'tmp/r22deps'))
from flint import fmpz_mat
from math import isqrt,gcd
from bisect import bisect_left,bisect_right
from collections import Counter
import time,json

def sol(H,idx):
    if not idx:return [0,1]
    M=fmpz_mat([[H[i][j] for j in idx]+[-H[i][0]] for i in idx])
    R,b,k=M.rref()
    b=int(b)
    j=0
    W=[0]*len(idx)
    for i in range(k):
        while j<len(idx) and not R[i,j]: j+=1
        assert j<len(idx) and R[i,j]==b
        W[j]=int(R[i,len(idx)])
        j+=1
    d=gcd(b,*W)
    if b<0:d=-d
    return [k,b//d]+[x//d for x in W]

def generate(path,stop):
    flags=bytearray([1])*100001
    flags[0]=flags[1]=0
    for p in range(2,317):
        if flags[p]:
            for v in range(p*p,len(flags),p):flags[v]=0
    primes=[p for p,e in enumerate(flags) if e]
    labels=[1]*66668
    ds={1:[1]}
    todo=[p for p in primes if 2<p<=46]
    start=time.monotonic()
    with path.open('w',encoding='ascii',newline='\n') as out:
        for n in range(22028,stop+1,4):
            while todo and todo[0]**3<=n:
                q=todo.pop(0)
                for i in range(q,len(labels),q):labels[i]*=q
            c=Counter(labels[n-p] for p in primes[bisect_left(primes,(n+2)//3):bisect_right(primes,(2*n)//3)])
            z=c.pop(1,0)
            B=isqrt(n)
            for u in c:
                if u not in ds:ds[u]=[j for j in range(1,317,2) if u%j==0]
            terms=sorted(set(j for u in c for j in ds[u] if j<=B))
            enc={v:i for i,v in enumerate(terms)}
            H=[[0]*len(terms) for _ in terms]
            for u,t in c.items():
                f=[enc[j] for j in ds[u] if j<=B]
                for i in f:
                    row=H[i]
                    for j in f:row[j]+=t
            idx=list(range(1,len(terms)))
            low=[i for i in idx if terms[i]**4<=n]
            single=[i for i in idx if flags[terms[i]]]
            o=[n,z,H[0][0],len(c),sol(H,low),sol(H,single),sol(H,idx)]
            out.write(json.dumps(o,separators=(',',':'))+'\n')
            if n%5000==0:print(n,len(terms),round(time.monotonic()-start,2),flush=True)

if __name__=='__main__':generate(D/'r22solve.jsonl',100000)
