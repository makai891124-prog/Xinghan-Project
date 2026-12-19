"""Optional discovery only. Check a candidate with r24thirtyone.py before relying on it."""
from r24eighteen import rows,terms,json
n=23276
c,qs=rows(n)
del c[1]

import numpy as np
D=sorted(c);cap=np.array([c[d] for d in D])
cols=sorted(j for j in D if j*j<=n)
print(cols)
X=np.array([[int(d%j==0) for j in cols] for d in D],float)
print(X.shape,np.linalg.matrix_rank(X),len(set(j for d in D for j in terms(d) if j*j<=n)))


w0=np.array([-10,-10,-10,-10,6,-10,-10,4,9,6,8,4,4,4,6,4,-5,4,8],float)
r=13+X@w0

from scipy.optimize import minimize
from collections import Counter
import time
start=time.time()
w0[8]=7;w0[16]=-3
r=13+X@w0
assert np.all((np.abs(r)<=3)|(r==-7))
st=Counter()
def cert(L,U,k,w):
   m=L.copy();slots=k-sum(L)
   if slots<0:return 0
   a=10**6
   wi=np.rint(a*w).astype(np.int64);rr=(a+X.astype(np.int64)@wi)
   for i in np.argsort(-np.abs(rr)):
       z=min(slots,U[i]-L[i]);m[i]+=z;slots-=z
       if not slots:break
   v=sum(int(m[i])*int(rr[i])**2 for i in range(len(m)))
   if v<2*a*a:return wi.tolist()
def prove(L,U,k,ref=w0/13,depth=0):
    st['total']+=1
    if st['total']%100==0: print(st,round(time.time()-start,2),flush=True)
    if sum(L)>k:return 0
    if (z:=cert(L,U,k,ref)):return z
    S=np.flatnonzero(U>L)
    M=U-L
    m=len(S)
    t=k-sum(L)
    D0=len(cols)
    def fun(v):return float(t*v[D0]+M[S]@v[D0+1:]+L@((1+X@v[:D0])**2))
    def jac(v):return np.r_[2*(L*(1+X@v[:D0]))@X,t,M[S]]
    def con(v):return v[D0]+v[D0+1:]-(1+X[S]@v[:D0])**2
    def cjac(v):return np.c_[-2*(1+X[S]@v[:D0])[:,None]*X[S],np.ones(m),np.eye(m)]
    v0=np.r_[ref,.06,np.maximum(0,(1+X[S]@ref)**2-.06)]
    opt=minimize(fun,v0,jac=jac,method='SLSQP',constraints=[dict(type='ineq',fun=con,jac=cjac)],bounds=[(None,None)]*D0+[(0,None)]*(m+1),options={'ftol':1.e-8,'maxiter':240})
    w=opt.x[:D0]
    if (z:=cert(L,U,k,w)):return z
    rr=1+X@w
    a=opt.x[D0];v=rr**2
    H=(v>a+1.e-5)&(M>0)
    J=np.flatnonzero((np.abs(v-a)<=1.e-5)&(M>0))
    ell=L+H*M
    ids=np.flatnonzero(M>0)
    if not len(ids) or t==0 or t>=sum(M):
        selected=U if t>=sum(M) else L
        w=np.linalg.lstsq(np.sqrt(selected)[:,None]*X,-np.sqrt(selected),rcond=None)[0]
        if (z:=cert(L,U,k,w)):return z
        print('found',[(d,int(c)) for d,c in zip(D,selected) if c],selected@((1+X@w)**2))
        raise RuntimeError()
    if len(J):
        q=np.c_[X*rr[:,None],np.ones(len(D))]
        y=np.linalg.lstsq(q[J].T,np.r_[np.zeros(D0),k]-ell@q,rcond=None)[0]
        z=np.maximum(0,np.minimum(M[J],y))
        dist=np.abs(z-np.rint(z))
        j=max(range(len(J)),key=lambda j:dist[j]/(1+z[j])**.7)
    if len(J) and dist[j]>.0001:
        i=J[j];b=int(L[i]+np.floor(z[j]))
    else:
        i=min(ids,key=lambda i:M[i]);b=min(U[i]-1,L[i]+1)
    st[D[i]]+=1
    l=L.copy();u=U.copy();l[i]=b+1;u[i]=b
    return [int(i),int(b),prove(L,u,k,w,depth+1),prove(l,U,k,w,depth+1)]
def run(k):
    low=np.flatnonzero(np.abs(r)<3)
    print('low labels',[(D[i],int(r[i])) for i in low])
    tree=[]
    for i in [-1,*low]:
        L=(r==-7).astype(int);U=cap.copy()
        U[low]=0
        if i>=0:L[i]=U[i]=1
        print('case',D[i] if i>=0 else 0,flush=True)
        tree.append(prove(L,U,k))
    print(st,time.time()-start)
    open("r24candidate"+str(k)+".json","w").write(json.dumps(tree))
run(30)