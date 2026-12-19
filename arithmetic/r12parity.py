"""Check the first pricing obstruction, and the hidden factor parity example."""
from r12check import tags,prime,prod,Counter
from math import isqrt
import json
def run():
    n=23276;T=tags(n)
    w={3:-10,5:-10,7:-10,13:-10,17:-10,19:-10,15:6,21:8,39:6,51:8,57:4,35:4,65:4,85:4,95:4,91:6,119:4,133:8,105:-4}
    assert len(set(t for t in T.values() if t))==36
    def factors(m):
        out=[]
        for i in range(2,isqrt(m)+1):
            while m%i==0:out.append(i);m//=i
        if m>1:out.append(m)
        return out
    def legal(d):
        A=factors(d)
        return d*d<=n and all(q**3<=n for q in A) and len(set(A))==len(A)
    assert {d for d in range(2,isqrt(n)+1) if legal(d) and any((n-p)%d==0 for p in T)}==set(w)
    score=sorted([(13+sum(v for d,v in w.items() if (n-p)%d==0))**2 for p,t in T.items() if t],reverse=True)
    assert sum(score[:28])==332 and sum(score[:29])==341
    assert factors(n-8081)==[3,5,1013] and factors(n-9791)==[3,5,29,31]
    assert T[8081]==T[9791]==(3,5)
    C={3:Counter(),4:Counter()}
    for p,t in T.items():
        A=factors(n-p)
        if len(A)==len(set(A)) and len(A) in C:C[len(A)][t]+=1
    assert sum((C[3]&C[4]).values())==1
    return dict(N=n,active=len(score),squares=dict(Counter(score)),shared=[C[i][3,5] for i in (3,4)])
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    print(json.dumps(run()))
