"""Two exact certificates in the middle third. Generation uses SymPy only
for candidate search and factor proposals. Independent verification uses
the embedded Lucas primality certificates and the Python standard library.
Usage: python r7four.py > r7four.json
       python r7four.py --verify r7four.json
"""
from collections import Counter
from itertools import combinations
from math import prod,isqrt
import json,sys
N=16*10**18
J=3
X=[19,269,271,4337,4339,4349,67003,67021]
Y=2519842
ROWS=[[0,5],[0,6],[0,7],[1,2],[1,5],[2,5],[0,5,6],[0,5,7],[0,6,7],[1,2,6],[1,2,7],[1,4,5],[1,4,6],[1,5,6],[1,5,7],[1,6,7],[2,3,4],[2,3,5],[2,3,7],[2,4,7],[2,5,6],[2,5,7],[2,6,7],[3,4,5],[3,4,7],[3,5,7],[4,5,6]]
SIGN=[-6,3,3,-3,3,3,3,3,-6,1,2,1,-1,-1,-3,1,1,1,-2,-1,-3,-1,2,-2,1,1,1]
def candidates(A,omega,isprime):
    U=prod(A)
    if len(A)==2 and omega==4:
        for r in range(Y+1,Y+1001,2):
            if not isprime(r):continue
            D=U*r
            for s in range(max(r+2,(N+J*D-1)//(J*D))|1,((J-1)*N)//(J*D)+1,2):
                p=N-D*s
                if p%3 and s%3 and p%5 and s%5 and isprime(s) and isprime(p):
                    yield [p,r,s]
    else:
        for r in range(max(Y+1,(N+J*U-1)//(J*U))|1,((J-1)*N)//(U*J)+1,2):
            p=N-U*r
            if p%3 and r%3 and p%5 and r%5 and isprime(r) and isprime(p):
                yield [p,r]

def proof_table(P):
    from sympy import factorint
    table={}
    def enter(n):
        if n<=10000 or n in table:return
        F={int(q):int(e) for q,e in factorint(n-1).items()}
        for q in F:enter(q)
        for a in range(2,1000):
            if pow(a,n-1,n)==1 and all(pow(a,(n-1)//q,n)!=1 for q in F):
                table[n]=[a,sorted(F.items())]
                return
        raise ArithmeticError(n)
    for n in sorted(P):enter(n)
    return [[q,*T] for q,T in sorted(table.items())]

def generate():
    from sympy import isprime
    out=[]
    P=set(X)
    for ids,sign in zip(ROWS,SIGN):
        A=tuple(X[i] for i in ids)
        entry=dict(label=list(A),vote=sign)
        for omega in ([4,3] if len(A)==2 else [4]):
            batch=[]
            for data in candidates(A,omega,isprime):
                batch.append(data)
                P.update(data)
                if len(batch)==118*abs(sign):break
            assert len(batch)==118*abs(sign), (ids,omega,len(batch),118*abs(sign))
            entry['omega'+str(omega)]=batch
        out.append(entry)
    return dict(N=N,j=J,axes=X,mass=118,power=6962,batches=out,lucas=proof_table(P))

def verify(W):
    assert (W['N'],W['j'],W['axes'],W['mass'],W['power'])==(N,J,X,118,6962)
    assert Y**3<=N<(Y+1)**3
    proven={q for q in range(2,10001) if all(q%d for d in range(2,isqrt(q)+1))}
    for n,a,F in W['lucas']:
        assert n>10000 and all(q in proven and e>0 for q,e in F)
        assert prod(q**e for q,e in F)==n-1
        assert pow(a,n-1,n)==1 and all(pow(a,(n-1)//q,n)!=1 for q,e in F)
        proven.add(n)
    assert len(set(X))==8 and all(x in proven and x**3<=N for x in X)
    assert (X[6]*X[7])**2>N and len(W['batches'])==27
    # Local sharpness. Prices below are 59 times the actual weights.
    # All singleton and pair columns used are within the product budget.
    block=dict(zip(X,[1,2,2,3,3,3,4,4]))
    prices={(1,):-56,(2,):-46,(3,):-32,(4,):-14,(1,2):43,(1,3):28,
            (1,4):12,(2,2):32,(2,3):20,(2,4):8,(3,3):12,(3,4):4}
    for a,b in combinations(X,2):
        if (block[a],block[b]) in prices:assert (a*b)**2<=N
    seen=set()
    check=Counter()
    switched=0
    for ids,sign,entry in zip(ROWS,SIGN,W['batches']):
        A=tuple(X[i] for i in ids)
        assert entry['vote']==sign and entry['label']==list(A)
        assert len(A)==2 or len(A)==3 and prod(A)**2>N
        price=59+sum(prices.get(tuple(block[q] for q in B),0)
                     for k in (1,2) for B in combinations(A,k))
        assert price==(1 if sign>0 else -1)
        for omega in ([4,3] if len(A)==2 else [4]):
            batch=entry['omega'+str(omega)]
            assert len(batch)==118*abs(sign)
            if omega==3:switched+=len(batch)
            for p,*rest in batch:
                assert p*J>=N and p*J<=(J-1)*N and p not in seen and p in proven
                assert p+prod(A)*prod(rest)==N and len(A)+len(rest)==omega
                assert len(set(A)|set(rest))==omega and all(q in proven and q**3>N for q in rest)
                seen.add(p)
        for k in range(4):
            for B in combinations(A,k):
                if prod(B)**2<=N:check[B]+=118*sign
    assert check.pop(())==118 and not any(check.values())
    assert len(seen)-switched==6962 and switched==2478 and 118**2==2*6962
    return dict(N=N,j=J,prime_rows=len(seen),changed=switched,columns=len(check),
        tables=len(W['lucas']),certificate_rows=6962,mass=118)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    if len(sys.argv)==3 and sys.argv[1]=='--verify':
        with open(sys.argv[2],encoding='utf-8-sig') as f:print(verify(json.load(f)))
    else:
        data=generate()
        verify(data)
        print(json.dumps(data,separators=(',',':')))
