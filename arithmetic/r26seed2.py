from scipy.optimize import linprog
import numpy as np,math,sys
from scipy.sparse import csr_matrix,hstack,vstack,block_diag
from functools import lru_cache
@lru_cache(None)
def mom(a,b,i,j=0):
 if i+j==0:return 1.
 def k(u):return (b**u-a**u)/u if u else math.log(b/a)
 p=int(i>0)
 return sum(math.comb(i-p,u-p)*math.comb(j-1+p,v-1+p)*k(u)*mom(a,b,i-u,j-v) for u in range(p,i+1) for v in range(1-p,j+1))
def cols(m,r=1.,p=.5):
 return [(i,j,k) for k in range(7) for j in range(7) for i in range(7) if p*i+r*(j+k)<=m+1.e-6]
def main(t,sz=8,step=.18,a=.5):
 def F(L,x,y,n):return np.stack([x**i*y**j*n**k for i,j,k in L],axis=1)
 def obj(L,h=1.):return [mom(0.,a,i)*mom(a,h,j,k) for i,j,k in L]
 C=cols(3,p=a)
 def grid(q):
    h=(3-q)/2 if q else 1.
    maxp=6.-q+1/sz if q else 6.
    def band(a,b,l):return np.linspace(a,b,l+1) if b-a>1e-6 else [a]
    for n in range(1+int(maxp/a)):
      for j in range(n+1):
        if abs(h-a)<1e-6 and j:continue
        if abs(h-1)<1e-6 and j!=n:continue
        for u in band(a*j,h*j,1+int((h-a)*j/step)):
         for v in band(h*(n-j),n-j,1+int((1-h)*(n-j)/step)):
          y=u+v
          for x in np.union1d(np.arange(0,maxp-y+1.e-6,step),[t-y,maxp-y,4-y-q]):
            if x>=-1e-7 and x+y<=maxp+1.e-6 and (q or x+y<=6.00001 or x+y>=5.999999):
             yield [x,y,n,u,j]
 x,y,n,u,j=np.array(list(grid(0))).T
 A=F(C,x,y,n);R=(x+y<t-1e-6)
 OA=[];OB=[];OY=[]
 for q in 1+np.arange(1,sz+1)/sz:
    h=(3-q)/2
    x,y,n,u,j=np.array(list(grid(q))).T
    z=F(C,x,y,n)
    D=cols(2*h,p=a)
    w=F(D,x,y,n)
    Y=obj(D)
    if a+1e-6<h<.9999:
       T=[s for s in cols(2*h,h,a) if sum(s[1:])>0]
       w=np.c_[w,F(T,x,u,j)]
       Y+=obj(T,h)
    fac=np.where(x+y<t-1.e-6,1,1/np.minimum(4,1+np.floor(6.00001-x-y-q+1/sz)))
    OA.append(np.vstack((z,z/5)));OB.append(np.vstack((-w,-w)))
    OY.extend(np.array(Y)*math.log(q/(q-1/sz)))
 V=np.r_[obj(C),-np.array(OY)]
 M=vstack([hstack([A,csr_matrix((len(A),len(OY)))]),hstack([np.vstack(OA),block_diag(OB)])]).tocsr()
 M.eliminate_zeros()
 b=np.zeros(M.shape[0]);b[:len(A)]=R

 # active-set selected on the original grid, then refine
 from pathlib import Path
 import json
 Cnum=len(C)
 def co(z):return np.array([int(i) for i in np.rint(z*1e11)]).tolist()
 def dump(z):
    o={'t':int(round(1e4*t)),'sz':sz,'den':10**11,'p':co(z[:Cnum]),'b':[]}
    pos=Cnum
    for w in OB:
       end=pos+w.shape[1]
       o['b'].append(co(z[pos:end]));pos=end
    Path(__file__).with_name('r26seed2.json').write_text(json.dumps(o))
 print(M.shape,flush=True)
 idx=np.arange(len(b))
 for step in range(1):
    z=linprog(-V,A_ub=M[idx],b_ub=b[idx],bounds=(-4,4),method='highs-ipm',options={'time_limit':260.})
    if not z.success: print(z.message);return
    vio=M@z.x-b
    print(step,'val',-z.fun,'err',max(vio),len(idx),flush=True)
    dump(z.x)
    np.savez(Path(__file__).with_name('r26act2.npz'),A=M[z.slack<1e-4].toarray(),b=b[z.slack<1e-4],obj=V)
    if max(vio)<1e-7:break
    bad=np.nonzero(vio>1e-7)[0]
    order=bad[np.argsort(vio[bad])]
    idx=np.unique(np.concatenate([idx[z.slack<1.e-4],order[-300:],order[::max(1,len(order)//180)]]))
if __name__=='__main__':main(1.25,sz=20,step=.255)
