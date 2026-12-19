"""Each row factors into exactly two or four primes counting multiplicity.
Use 3 to 6 complements x^3*y and their singleton companions in a fixed window.
Only a sparse list of large N is tested. All positive results use trial division.
"""
from collections import Counter
from itertools import combinations
from math import prod
from r6even import prime,primes
import json
def trial(n,shared=True):
    lo=(n+2)//3
    hi=2*n//3
    c=0
    while (c+1)**3<=n:c+=1
    L=[x for x in primes if x<=c and n%x]
    E=[]
    for x in L:
        if x**3*c<lo:continue
        if x**4>=hi:break
        hits=[]
        for y in L:
            if x**3*y>hi:break
            if x**3*y>=lo and (x*y)**2>n and prime(n-x**3*y):
                hits.append([x,y])
                if len(hits)==6:break
        if shared:
            if len(hits)>len(E):E=hits
        else:E=(E+hits)[:6]
        if len(E)==6:break
    if len(E)<(6 if shared else 3):return dict(N=n,success=False,reason='six edges not found',found=len(E))
    b=next(z for z in range(1,5) if len(E)*z>=2*z+4)
    rows=[[n-x**3*y,b,[x,x,x,y]] for x,y in E]
    for q,k in Counter(q for a in E for q in a).items():
        need=k*b
        for r in range(max(c+1,(lo+q-1)//q)|1,hi//q+1,2):
            if prime(r) and prime(n-q*r):
                rows.append([n-q*r,-1,[q,r]])
                need-=1
                if not need:break
        if need:return dict(N=n,success=False,reason='not enough prime singleton companions')
    assert len(rows)==len({p for p,_,_ in rows})==(1+2*b)*len(E)
    cols=Counter()
    for p,s,f in rows:
        assert n==p+prod(f) and lo<=p<=hi and prime(p) and all(prime(q) for q in f)
        assert len(f) in (2,4)
        a=set(q for q in f if q**3<=n)
        assert a
        for k in range(1,len(a)+1):
            for A in combinations(a,k):
                d=prod(A)
                if d*d<=n:cols[d]+=s
    assert all(x==0 for x in cols.values())
    assert sum(s for p,s,f in rows)**2>=2*sum(s*s for p,s,f in rows)
    return dict(N=n,success=True,cap=b,shared=len(set(p for p,q in E))==1,edges=E,rows=rows)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    samples=[10**i for i in range(6,13)]
    samples+=[2*prod(primes[:k]) for k in range(7,12)]
    samples+=[2**k for k in [24,27,30,33,36,39]]
    samples+=list(range(100000000,100000256,4))
    samples=sorted(set(samples))
    assert all(x%4==0 and x<=10**12 for x in samples)
    data=[]
    for n in samples:
        z=trial(n)
        if not z['success']:z=trial(n,False)
        data.append(z)
    print(json.dumps(dict(algorithm='common x first, then variable x; 3 to 6 x^3*y rows; matching singleton rows',j=3,samples=data),separators=(',',':')))
