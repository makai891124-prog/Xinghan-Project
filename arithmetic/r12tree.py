"""Candidate generator. A separate integer-only script certifies every branch."""
import numpy as np
from scipy.optimize import linprog
from r12cover import primes,Counter,combinations,prod
import json,sys
from pathlib import Path
def run(n,k):
    ps=primes(n)
    tags=Counter(tuple(q for q in ps[:11] if q**3<=n and (n-p)%q==0) for p in ps if n<=3*p<=2*n)
    del tags[()]
    ts=sorted(tags)
    cols=sorted({prod(t) for T in ts for j in range(1,len(T)+1) for t in combinations(T,j) if prod(t)**2<=n})
    G=np.array([[int(prod(T)%c==0) for c in cols] for T in ts],float)
    m,d=G.shape
    cnt=[0]
    def solve(lo,hi):
        cnt[0]+=1
        if cnt[0]%100==0:print(cnt,file=sys.stderr,flush=True)
        if sum(lo)>k or sum(hi)<k:return None
        C=np.r_[np.zeros(d),k-sum(lo),hi-lo,lo]
        A=[];b=[]
        def extend(t):
            A.append(np.column_stack((G*(2*t[:,None]),np.zeros(m),np.zeros((m,m)),-np.eye(m))))
            b.append(t*t-2*t)
        for t in [1,-1,3/13,-3/13,-7/13,1/13,-1/13]:extend(np.full(m,t))
        eq=np.column_stack((np.zeros((m,d)),-np.ones(m),-np.eye(m),np.eye(m)))
        den=10**8
        for i in range(50):
            opt=linprog(C,np.vstack([eq]+A),np.concatenate([np.zeros(m)]+b),bounds=[(-5,5)]*d+[(0,None)]*(2*m+1))
            assert opt.success
            r=G@opt.x[:d]+1;extend(r)
            W=np.rint(opt.x[:d]*den).astype(np.int64)
            E=[(den+int(t))**2 for t in G.astype(np.int64)@W]
            top=sum(int(c)*v for c,v in zip(lo,E))+sum(sorted([v for c,v in zip(hi-lo,E) for _ in range(c)],reverse=True)[:k-int(sum(lo))])
            if top<2*den**2:
                return list(map(int,W))
            if top/den**2-opt.fun<2e-8:break
        x=lo-opt.ineqlin.marginals[:m]
        frac=abs(x-np.round(x))
        j=int(np.argmax(frac))
        if frac[j]<1e-6:
            if opt.fun<2-1e-6:raise RuntimeError('uncertain')
            from r12compress import rational
            g=np.column_stack((np.ones(m),G))
            sizes=np.rint(x).astype(int)
            Z=rational(sizes,g)
            assert sum(z*z*int(c) for z,c in zip(Z,sizes))<=.5
            rows=[]
            for T,c,z in zip(ts,sizes,Z):
                rows.extend([[p,str(z)] for p in [p for p in ps if n<=3*p<=2*n and tuple(q for q in ps[:11] if q**3<=n and (n-p)%q==0)==T][:c] if z])
            print('FOUND',n,k,len(rows),cnt,file=sys.stderr,flush=True)
            Path(__file__).with_name(f'r12found{n}-{k}.json').write_text(json.dumps([n,rows]))
            raise StopIteration
        a=int(x[j]);u=hi.copy();u[j]=a;v=lo.copy();v[j]=a+1
        assert lo[j]<=a<hi[j]
        return dict(t=ts[j],bound=a,left=solve(lo,u),right=solve(v,hi))
    try:
        ans=solve(np.zeros(m,dtype=int),np.array([min(k,tags[t]) for t in ts]))
        print('EXCLUDED',n,k,cnt,file=sys.stderr,flush=True)
        return dict(n=n,k=k,D=10**8,cols=cols,tree=ans)
    except StopIteration:return None
if __name__=='__main__':
    for k in [29,30]:
        out=run(23276,k)
        if out is not None:
            Path(__file__).with_name(f'r12exc{k}.json').write_text(json.dumps(out))
        else:break
