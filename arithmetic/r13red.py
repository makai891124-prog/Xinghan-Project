"""Exact finite arithmetic for r13red.md. This checks neither zero estimates
nor the prime asymptotics. Standard library only."""
from fractions import Fraction as F
from itertools import product
from collections import deque

def parameters():
    q=F(38,100); gamma=F(15,52); alpha=F(1,2)
    b=F(1,8); c=F(12,5)
    assert 2*q*c<2
    s=1-2*b; t=2*b*c
    assert (s,t)==(F(3,4),F(3,5))
    assert s-1+t*gamma < 0
    assert s-1+(2+t)*gamma-alpha==0
    assert s+(t-1)*gamma==F(33,52)>1-q
    alpha=F(1,3);gamma=F(2,9)
    assert s-1+(2+t)*gamma-alpha < 0 and s-1+t*gamma < 0
    assert s+(t-1)*gamma < F(2,3)
    for tau in [F(1,10**j) for j in (4,7,10)]:
        m=2*tau.denominator
        step=F(1,6*m+1)
        assert 4*step < tau/2
        assert F(1,2)-tau/2-F(14,100)>F(1,3)
        assert F(1,2)-tau/4-F(9,100)<F(1,2)-tau
        assert F(1,2)+2*tau < F(3,4)
        assert 2*(F(1,2)-2*tau)<1
    print("Exponent checks passed: 33/52, 2/3, 1/2 (with epsilon losses)")

def reflect(m):
    length=2*m; S=3*m+1
    def chain(a):
        vertices={i for i in range(1,length+1)
                  if any(1<=k-i<=length for k in (a,a+1))}
        assert vertices==set(range(max(1,a-length),min(length,a)+1))
        center=(a+1)//2
        assert center in vertices and 2*center in (a,a+1)
        reached={center}; queue=deque([center])
        while queue:
            j=queue.popleft()
            for k in (a-j,a+1-j):
                if 1<=k<=length and k not in reached:
                    reached.add(k);queue.append(k)
        assert reached==vertices
        return vertices
    u=chain(S);v=chain(m+1)
    assert u&v=={m+1}
    for i in range(1,length):
        js=chain(S-i)
        assert js=={j for j in range(1,length+1) if m+1<=i+j<=S}
        assert m+1<=m+i<=S+1
    assert m+1<=m+length<=S+1
    assert F(8*length*(16*length**2+2),1000*length**3)<F(1,3)
    assert F(2*length+1,1000*length**3)<F(1,2)
    step=F(1,6*m+1)
    assert (length+F(1,100))*step < F(1,3)
    for a in [S,S+1,S+2]:
        assert (a-F(3,100))*step > F(1,2)+F(4,10)*step
        assert (a+F(3,100))*step < F(1,2)+4*step
    for a in [m+1,m+2]:
        assert (a-F(2,100))*step+F(1,3)+step > F(1,2)+F(4,10)*step
        assert (a+F(2,100))*step+F(1,3)+2*step < F(1,2)+4*step
    assert F(1,3)+2*step < F(2,5) < F(1,2)-4*step

def product_ranges():
    for factors in [[(750,800),(570,620)],[(750,800)]*3,
                    [(670,680)]*2+[(1050,1060)],[(670,680)]*2+[(1020,1030)]*2,
                    [(1000,1010),(460,470)],[(1000,1004)]*3+[(460,470)]]:
        x=y=F(1)
        for i,j in factors:x*=F(i,1000);y*=F(j,1000)
        assert F(35,100)<x<y<F(65,100)
    assert F(102,100)**3>F(103,100)
    assert F(1004,1000)**2 < F(101,100)
    print("Complement bands checked")

def identity():
    # Exhaust all downward-closed affordable pair patterns. A missing triple
    # implies the same third-difference relation, independent of the pairs.
    for a,b,c in product((0,1),repeat=3):
        for k in range(7):
            def value(mask):
                single=[1,2,4];pairs=[3,5,6]
                if k==0:return 1
                if k<=3:return int(mask & single[k-1] == single[k-1])
                m=pairs[k-4]
                return int((a,b,c)[k-4] and mask&m==m)
            assert value(7)==int(k==0)+sum(value(i) for i in [3,5,6])-sum(value(i) for i in [1,2,4])
    print("Third differences and all affordable pair masks checked")

if __name__=="__main__":
    if not __debug__:raise RuntimeError('Run without -O')
    parameters()
    for m in (100,105,257):reflect(m)
    print("Reflection intervals, overlap, coefficient propagation checked for m=100,105,257")
    product_ranges()
    identity()
