"""Bernstein enclosure for each prime-price band. All accepted bounds use exact integers."""
from math import comb as C, factorial, lcm, prod
from fractions import Fraction as Q
from pathlib import Path
from functools import lru_cache
from itertools import product
import numpy as np
import json,sys
D=Path(__file__).parent
H=10000
def cols(m,r=H):
 return [(i,j,k) for k in range(7) for j in range(7) for i in range(7) if H*i//2+r*(j+k)<=m]
P=cols(3*H)
def features(h):
 return [(s,False) for s in cols(2*h)]+[(s,True) for s in cols(2*h,h) if H//2<h<H and sum(s[1:])>0]
def boxes(t,sz):
 assert H%(2*sz)==0 and H<=t<=2*H
 for n in range(13):
    l,r=n*H//2,min(n*H,6*H)
    if l<t:
        yield (0,0,n,0,1,1,6*H-t,[(0,6*H-t),(l,min(t,r)),(0,0)])
    if r>=t:
        yield (0,0,n,0,1,0,6*H,[(0,6*H-max(t,l)),(max(t,l),r),(0,0)])
 for b in range(1,sz+1):
    h=H-b*H//(2*sz)
    lim=5*H-(b-1)*H//sz
    for n in range(1+2*lim//H):
      for j in range(n+1):
        if h==H//2 and j:continue
        U=(j*H//2,j*h);V=((n-j)*h,(n-j)*H)
        if U[0]+V[0]>lim:continue
        for fac in [1,5]:
          yield b,h,n,j,fac,0,lim,[(0,lim-U[0]-V[0]),U,V]
@lru_cache(None)
def mat(d,l,r):
 # scaled by d! H^d; B[k,i] Bernstein control of t^i on [l/H,r/H]
 return np.array([[sum(C(i,j)*C(k,j)*(factorial(d)//C(d,j))*l**(i-j)*(r-l)**j*H**(d-i)
             for j in range(min(k,i)+1)) for i in range(d+1)] for k in range(d+1)],dtype=object)
@lru_cache(None)
def split(d,right):
 # scaled by 2^d
 if right:return split(d,False)[::-1,::-1]
 return np.array([[C(i,j)*2**(d-i) if j<=i else 0 for j in range(d+1)] for i in range(d+1)],dtype=object)
def linear(A,M,i):
 x=np.moveaxis(A,i,0)
 return np.moveaxis((M@x.reshape(x.shape[0],-1)).reshape(x.shape),0,i)
def controls(o,box):
 b,h,n,j,fac,shift,lim,rect=box
 deg=(6,6,0) if shift else (6,3,3 if b else 0)
 A=np.zeros(tuple(d+1 for d in deg),dtype=object)
 def add(s,c,inner):
    i,y,a=s
    c=c*(j if inner else n)**a
    if shift:
       # x=z+t-u, y=u
       for z in range(i+1):
          for u in range(i-z+1):
             A[z,u+y,0]+=c*C(i,z)*C(i-z,u)*(-1)**u*o['t']**(i-z-u)*H**(6-i+z+u)
    elif inner or not b:A[i,y,0]+=c
    else:
       for v in range(y+1):A[i,y-v,v]+=c*C(y,v)
 for s,c in zip(P,o['p'],strict=True):add(s,c,False)
 if b:
    for (s,f),c in zip(features(h),o['b'][b-1],strict=True):add(s,-fac*c,f)
 den=o['den']*fac*(H**6 if shift else 1)
 for i,(d,(l,r)) in enumerate(zip(deg,rect)):
    A=linear(A,mat(d,l,r),i)
    den*=factorial(d)*H**d
 return A,den
def search(o,box,eps,exact,verbose=False):
 b,h,n,j,fac,shift,lim,rect=box
 A,den=controls(o,box)
 if exact:
    A=A*eps.denominator-den*eps.numerator
 else:
    A=A.astype(float)/den-float(eps)
 nodes=0
 def walk(A,L,R,den,depth):
    nonlocal nodes
    nodes+=1
    high=A.max()
    if high<=0:return None
    if not shift and sum(L)>lim:return None
    if not exact and depth>24:return None
    if depth>125:raise ValueError(('depth',box,L,R))
    if exact:
       if A[0,0,0]>0:raise ValueError(('bound',box,L))
    else:
       # locate an actual violating point cheaply before further subdivision
       ids=np.unravel_index(A.argmax(),A.shape)
       t=[ids[i]/max(1,d-1) for i,d in enumerate(A.shape)]
       rem=lim-sum(L)
       for i in range(3):
         if not shift and R[i]>L[i]:
            t[i]=min(t[i],max(rem,0)/(R[i]-L[i]))
            rem-=t[i]*(R[i]-L[i])
       z=A
       for d,w in zip(A.shape,t):
         z=np.array([C(d-1,k)*w**k*(1-w)**(d-1-k) for k in range(d)])@z.reshape(d,-1)
       if z.item()>0:
         return [float(z.item()+float(eps))]+[float((L[i]+(R[i]-L[i])*t[i])/H) for i in range(3)]
    def gap(i):
       if R[i]==L[i] or A.shape[i]==1:return -1
       return max(abs(np.diff(A,axis=i)).flat)
    i=max(range(3),key=gap)
    d=A.shape[i]-1
    if exact:m=(L[i]+R[i])/2
    else:m=(L[i]+R[i])*.5
    result=None
    for right in (False,True):
       X=L.copy();Y=R.copy()
       if right:X[i]=m
       else:Y[i]=m
       if not shift and sum(X)>lim:continue
       M=split(d,right)
       B=linear(A,M if exact else M.astype(float)/(2**d),i)
       r=walk(B,X,Y,den,depth+1)
       if r and (not result or r[0]>result[0]):result=r
    return result
 tp=Q if exact else float
 result=walk(A,[tp(r[0]) for r in rect],[tp(r[1]) for r in rect],den,0)
 return nodes,result

# Exact enclosures. Every moment has nonnegative coefficients in the log moments.
@lru_cache(None)
def ln(r,up):
    assert 1<=r<=2
    v=(r-1)/(r+1)
    m=25
    return sum(2*v**(2*i+1)/(2*i+1) for i in range(m))+(2*v**(2*m+1)/((2*m+1)*(1-v*v)) if up else 0)
@lru_cache(None)
def moment(a,b,i,j,up):
    if i+j==0:return Q(1)
    if b==a:return Q(0)
    def kern(u):return (b**u-a**u)/u if u else ln(b/a,up)
    p=int(i>0)
    return sum(C(i-p,u-p)*C(j-1+p,v-1+p)*kern(u)*moment(a,b,i-u,j-v,up)
               for u in range(p,i+1) for v in range(1-p,j+1))
def score(o,upper):
 ans=Q(0);sz=o['sz']
 for b,m in enumerate([o['p']]+o['b']):
    h=H-b*H//(2*sz)
    F=features(h) if b else [(s,False) for s in P]
    for ((i,j,k),inner),coef in zip(F,m,strict=True):
       c=Q(coef if not b else -coef,o['den'])
       up=upper if c>=0 else not upper
       end=Q(h,H) if inner else Q(1)
       weight=ln(Q(sz+b,sz+b-1),up) if b else Q(1)
       assert (3*H if not b else 2*h)>=i*H//2+(j+k)*end*H
       ans+=c*weight*moment(Q(0),Q(1,2),i,0,up)*moment(Q(1,2),end,j,k,up)
 return ans
def verify(path,eps,lower):
 if not __debug__:raise RuntimeError('No -O')
 o=json.loads((D/path).read_bytes())
 assert len(o['b'])==o['sz'] and o['den']>0 and all(type(c)==int for c in o['p']+sum(o['b'],[]))
 lo=score(o,False);hi=score(o,True)
 if o['t']==12400:
    assert sum(abs(c)*Q(5,4)**(i+j)*2**k for c,(i,j,k) in zip(o['p'],P,strict=True)) < 120*o['den']
    assert o['sz']==20 and len(o['p'])+sum(map(len,o['b']))==293
 if o['t']==12500:
    assert sum(abs(c)*Q(5,4)**(i+j)*2**k for c,(i,j,k) in zip(o['p'],P,strict=True)) < 69*o['den']
    assert len(P)==30 and len(o['p'])+sum(map(len,o['b']))==293
 print(path,'bounds x 1e12',lo*10**12//1,hi*10**12//1+1,'target',Q(o['t'],6*H),flush=True)
 assert hi-lo<Q(1,10**15)
 count=0;total=0
 for box in boxes(o['t'],o['sz']):
    k,r=search(o,box,eps,True)
    assert r is None
    total+=k
    count+=1
 print('integer Bernstein all boxes',count,'visited',total,'errors per box <=',eps,'net lower x 1e9', (lo-5*eps)*10**9//1,flush=True)
 assert lo-5*eps>lower>0
if __name__=='__main__':
 verify('r26polys.json',Q(1,5000),Q(3,1000))
 verify('r26polys2.json',Q(1,24000),Q(14,10000))
 verify('r26polys3.json',Q(1,80000),Q(37,100000))
