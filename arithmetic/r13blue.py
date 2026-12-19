from fractions import Fraction as Q
U=100000
d=3300
A,C=4200,13320
Y0,Y1=24000,30020
X0,X1=32150,33320
L=10**18
h=20
def loss(t):
 return 4*d*U*L//(t*(t-2*d))+1
def ramp(v,r,n):
 m=min(n,(max(0,v)+r-1)//r)
 return m*v-r*m*(m-1)//2
def chunk(x,z,c):
 k0,k1=U-z,U-x
 if c+x<=50000:return 0
 v=c+2*h
 t0,t1=k0-v,k1-c
 low=max(6*Y0,3*t1,6*(k1-2*c))
 high=min(6*Y1,4*t0)
 F=loss(t0)
 fac=8*U*L//(6*(t1-d)**2)
 g=F//fac+1
 if high<low+g:return 0
 H=6*(t0-c-h)
 W=6*(t1-d)
 I=max(A//h,(c+h-C)//h,((c+h-d)//(3*h)+1),
  (low+g-H+6*h-1)//(6*h),(W+g-high+12*h-1)//(12*h),(W+g-H+18*h-1)//(18*h))
 M=(c+2*h-1)//(2*h)
 n=max(0,M-I)
 span=n*(high-low)-ramp(high-H-6*h*I,6*h,n)-ramp(W-low-12*h*I,12*h,n)
 return (span*fac-n*F)*8*h*h//(v*v)
def margin(x,z):
 k0=U-z
 return sum(chunk(x,z,c) for c in range(16000,26640,h))-sum(h*loss(k0-y-h)//y+1 for y in range(Y0,Y1,h))
bounds=[32150,32350,32600,32900,33320]
results=[margin(x,z) for x,z in zip(bounds,bounds[1:])]
print(results)
assert (Y1-Y0)%h==(C-A)%h==0
assert min(results)>0
third=Q(U,3);m,k,g,H=831,1659,17,1668
assert Q(d,2)*(1+Q(d*d,53360*(53360-2*d)))<k
assert k<2*m<H and 1667-4>k and 2*836-1667>=4
assert 836+m<=H and 2*(H-k)>g and 98*g>2*m
assert 7700//4+2+98<=2040
assert 20000-2040*8>0
for a in [A,C]:
 W=third/2-a;center=U//4+W/4
 assert center+H+m<X0 and center-H-m>16500
 assert 2*center-X1>16500 and X1-center<7700
 assert 2*center-H>U//2+5
 assert 2*center+H<U//2+W-5
 assert 2*third+W/2-2*X1>0
 assert 2*third+W/2-2*(center+836)-3*H>0
assert 2*X1<2*third-5
assert 2*C<Y1<third-d
assert X0+Y0>U//2 and 3*Y0>U-X0
assert 3*X0<U-2*k-30
assert X1-X0>1150 and 1150+(third-32180)/2>k and X1-32180<1150
print('All propagation conditions passed.')

def direct(x,z):
    k0,k1=U-z,U-x
    bysum={}
    for i in range(A,C,h):
        for j in range(i+h,C,h):
            c=i+j
            if x+c<=U//2 or j+h>=2*i+d:continue
            t0,t1=k0-c-2*h,k1-c
            lo=max(6*Y0,3*t1,6*(k1-2*c),6*(t1-2*i-d))
            hi=min(6*Y1,4*t0,6*(t0-j-h))
            fac=8*U*L//(6*(t1-d)**2)
            score=(hi-lo)*fac-loss(t0)
            if score>0:bysum[c]=bysum.get(c,0)+score
    for c in range(16000,26640,h):
        assert bysum.get(c,0)*8*h*h//(c+2*h)**2==chunk(x,z,c)
    return sum(score*8*h*h//(c+2*h)**2 for c,score in bysum.items())-sum(h*loss(k0-y-h)//y+1 for y in range(Y0,Y1,h))
assert results==[direct(x,z) for x,z in zip(bounds,bounds[1:])]
print('All groups checked twice.')
