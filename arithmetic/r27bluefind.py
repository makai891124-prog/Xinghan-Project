from itertools import combinations, islice
from math import prod
from pathlib import Path
import json, sympy as sp, numpy as np
from r25find import certify
def find(N,perm):
    A=list(sp.primerange(int((N/3)**.2)+1,int((N*2/3)**.2)+1))
    m=len(A);pairs=list(combinations(A,2))
    def select(k):
        for S in combinations(A,k):
            for d in combinations(S,5-k):
                t=S+d
                if sp.isprime(N-prod(t)):yield t
    groups=[list(islice(select(k),cap)) for k,cap in [(3,None),(4,5000),(5,2000)]]
    def mat(g,c):
        return np.array([[int(set(e)<=set(t)) for t in g] for e in ([(x,) for x in A] if c==1 else pairs)],dtype=np.float64)
    D,Q,P=groups
    print('sizes',m,list(map(len,groups)),flush=True)
    z=mat(D,2);x=mat(Q,1);w=mat(P,1)
    print('spectrum', np.linalg.eigvalsh(z@z.T)[[0,-1]],np.linalg.eigvalsh(x@x.T)[[0,-1]],flush=True)
    p=np.ones(len(P))/len(P)
    q=x.T@np.linalg.solve(x@x.T,4/5*w@p)
    d=z.T@np.linalg.solve(z@z.T,15*mat(Q,2)@q-6*mat(P,2)@p)
    print(d@d,225*q@q,36*p@p,1/(d@d+225*q@q+36*p@p),flush=True)
    if perm:
        data=certify(groups,N,round(N**(1/3)))
        data['axes']=A
        Path(__file__).with_name('r27blue.json').write_text(json.dumps(data,separators=(',',':'))+'\n','ascii')
if __name__=='__main__':find(7910506851707460,True)