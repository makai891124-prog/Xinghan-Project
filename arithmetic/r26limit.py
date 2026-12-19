"""Exact truncated-moment obstruction, evaluated at log(2) by rational intervals."""
from fractions import Fraction as Q
from math import comb
def plus(a,b):return a[0]+b[0],a[1]+b[1]
def mul(a,b):
 w=[x*y for x in a for y in b];return min(w),max(w)
def fac(a,p):return mul(a,(p,p))
def obstacle():
 if not __debug__:raise RuntimeError("No -O")
 order=51
 a=sum(2*Q(1,3)**i/i for i in range(1,order,2))
 b=a+3*Q(1,3)**order
 assert b<1
 base=[1,1,Q(3,2),Q(17,6)]
 m=[(1-b,1-a)]
 for k in range(1,4):
    v=sum(Q(comb(k,i)*3**(k-i)*(-1)**i*(2**i-1),i) for i in range(1,k+1))
    I=plus(fac((a,b),3**k),(v,v))
    m.append(plus((base[k],base[k]),fac(I,-Q(2,3)*Q(3,4)**k)))
 for p,q in [(1,0),(-Q(31,25),1),(4,-1)]:
    h=[plus(fac(m[i],p),fac(m[i+1],q)) for i in range(3)]
    det=plus(mul(h[0],h[2]),fac(mul(h[1],h[1]),-1))
    print('p,q',p,q,'lower bounds first minor and determinant per million',
       h[0][0]*10**6//1,det[0]*10**6//1)
    assert h[0][0]>0 and det[0]>0
 def add(*args):return (sum(z[0] for z in args),sum(z[1] for z in args))
 def div(a,b):
    assert b[0]*b[1]>0
    return mul(a,(1/b[1],1/b[0]))
 low,high=Q(1241,1000),Q(399,100)
 def joint(i):return add(fac(m[i],low*high),fac(m[i+1],-low-high),m[i+2])
 mid=div(joint(1),joint(0))
 assert low<mid[0]<=mid[1]<high
 def mass(X,Y,Z):
    def diff(A,B):return add(A,fac(B,-1))
    return div(add(m[2],fac(mul(add(Y,Z),m[1]),-1),mul(m[0],mul(Y,Z))),mul(diff(X,Y),diff(X,Z)))
 l=(low,low);h=(high,high)
 weights=[mass(l,mid,h),mass(mid,l,h),mass(h,l,mid)]
 print('interior node and weights, floor x 1e9',mid[0]*10**9//1,[v[0]*10**9//1 for v in weights])
 assert all(v[0]>0 and v[1]-v[0]<Q(1,10**12) for v in weights)
if __name__=='__main__':obstacle()

