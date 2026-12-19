"""Optional candidate generation for 47 and 103 rows, requires SymPy."""
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
import sympy as sp
import json
from r25find import certify

N=8*10**15
U=200000
M=isqrt(N)

def ok(t):
    p=N-prod(t)
    return N<=3*p<=2*N and sp.isprime(p)

def hidden(t,n):
    v=max(U,N//(3*prod(t)))
    L=[]
    while len(L)<n:
        v=int(sp.nextprime(v))
        if 3*v*prod(t)>2*N or v<=U:return
        if ok(t+(v,)):L.append(t+(v,))
    return L

def high(a,b,n,used):
    lo=M//b
    hi=min(M//a,U)
    out=[]
    for h in sp.primerange(lo+1,hi+1):
        if h in used:continue
        for k in sp.primerange(max(h,N//(3*a*b*h))+1,min(hi,2*N//(3*a*b*h))+1):
            if k in used:continue
            if not ok((a,b,h,k)):continue
            out.extend(hidden((a,h),1)+hidden((a,k),1)+[(a,b,h,k)])
            used.update([h,k])
            if len(out)==3*n:return out
            break
    raise RuntimeError((a,b,lo,hi))

def solve():
    a,b,c,d,f=557,607,1181,2237,8123
    assert all(sp.isprime(p) for p in [a,b,c,d,f])
    for e in sp.primerange(3750,5200):
        F=(a,b,c,d,e)
        if not ok(F):continue
        used=set()
        A=[F]+hidden((a,b,d),2)+hidden((a,e),2)+hidden((b,e),2)+hidden((c,e),1)+hidden((e,f),3)
        for i,j,n in [(a,c,2),(b,c,2),(c,d,2),(c,e,1),(d,e,2),(e,f,3)]:
            A+=high(i,j,n,used)
        return A

def chain():
    a,b,c,d,e,f,g = [int(sp.nextprime(i)) for i in [450,700,1100,1710,2680,4180,6550]]
    used=set()
    out=[]
    for t,r in [((a,b,c),9),((b,c,d),4),((c,d,e),2),((d,e,f),2),((a,b),3),
                ((a,c),6),((b,c),5),((b,d),4),((c,e),2),((d,f),2),((f,g),1)]:
        out.extend(hidden(t,r))
    for i,j,n in [(a,b,3),(b,c,5),(c,d,6),(d,e,4),(e,f,2),(f,g,1)]:
        out+=high(i,j,n,used)
    return out

if __name__=='__main__':
    g=solve()
    q=chain()
    print(len(g),len(q),q[:18])
    data=certify([g,q],N,U)
    Path(__file__).with_name('r26blue.json').write_text(json.dumps(data,indent=1)+'\n',encoding='ascii')
