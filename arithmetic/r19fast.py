"""Check a contracted dual in the free incidence model. All coordinates integral in eta/(3200 n)."""
from collections import Counter
from itertools import combinations
from fractions import Fraction as Q
import math, json

def upper(n):
    m=n-2
    J=12*m+243+24*m.bit_length()
    assert (J-12*m-242-24*m.bit_length())*3*J>=24*m
    return J

def build(n):
    assert n >= 30
    J=upper(n)
    e=3200*n
    a=e*n
    # log_N q = 1/6 + x. Axis identities and coordinates are separate.
    x=[]
    def new(v):
        assert -a < v < a
        x.append(v)
        return len(x)-1
    c=Counter()
    def emit(w,*row):
        assert len(set(row))==len(row)
        total=sum(x[i] for i in row)
        if len(row)==2:assert total<0
        else:assert len(row)==3 and 0<total<e
        c[tuple(sorted(row))]+=w
    def R(w,u,v,t):
        emit(w,u,v,t)
        emit(-w,u,v)
        emit(-w,u,t)
    # 1 - 3 F_D
    s=e//16
    d=new(-11*s//2)
    l,r=new(-2*s),new(-2*s)
    b=[new(5*s) for _ in range(3)]
    g=new(s)
    emit(J,*b)
    for v in b:
        emit(-J,l,r)
        for u in (l,r):
            emit(-J,u,v,g)
            emit(J,u,g)
        emit(J,l,r,v)
        R(2*J,d,v,g)
    for v,t in combinations(b,2):R(-J,d,v,t)
    # Anchor: -3 R gives 3 F_0
    t0=a-e//4
    t=t0
    u=new(-t)
    v=new((a+e//4)//2)
    w=new(a+e//4-x[v])
    assert x[v]+x[w]>a
    R(-3*J,u,v,w)
    m=n-2
    step=e-1600
    y=[new((j+2)*step) for j in range(m)]
    z=[new(t0+800-x[v]) for v in y]
    for i in range(m):
        nxt=new(-t+step)
        k=m-i
        q,h=divmod(3*J,k)
        for j in range(k):
            assert x[y[j]]+x[z[i+j]]==t+800
            R(q+(j<h),u,y[j],z[i+j])
            R(-q-(j<h),nxt,y[j],z[i+j])
        t-=step
        u=nxt
    assert t==9*e//4-e//n
    for t1 in [32*e//25,33*e//50,-x[d]]:
        nxt=d if t1==-x[d] else new(-t1)
        v=new((t+e//64)//2)
        w=new(t+e//64-x[v])
        R(3*J,u,v,w)
        R(-3*J,nxt,v,w)
        t=t1
        u=nxt
    assert u==d
    # Recompute the original constant, all singleton and all affordable pair columns.
    bal=Counter()
    c={row:w for row,w in c.items() if w}
    for row,h in c.items():
        for k in range(len(row)+1):
            for part in combinations(row,k):
                if k*2*a+2*sum(x[i] for i in part)<=6*a:
                    bal[part]+=h
    assert bal.pop(())==J and not any(bal.values())
    L=sum(map(abs,c.values()))
    loss=sum(2*((3*J)//k+(3*J+k-1)//k) for k in range(2,m+1))
    assert L<=(121+6*m)*J+loss
    assert 2*L<=J*J
    assert 72*n*n<=L
    # Independent primal: evaluate p and h from integer coordinates.
    def S(u):return 2*a+2*u+2*max(u,0)-e*(u<=0)
    def P(u,v):return 2*max(u+v,0)+2*max(u+v-a,0)-e*(u<=0 and v<=0)
    def f(row):
        y=[x[i] for i in row]
        ans=6*a+sum(S(v)-6*a for v in y)
        for u,v in combinations(y,2):
            cost=P(u,v)-S(u)-S(v)+6*a
            if u+v>a:assert cost==0
            else:ans+=cost
        assert abs(ans)<=e
        return ans
    assert sum(h*f(row) for row,h in c.items())==6*a*J
    return dict(n=n,M=J,bulk=m,tail=3,axes=len(x),labels=len(c),norm=str(Q(L,J)),
                necessary=72*n*n,sufficient=L,ratio=round(L/(72*n*n),7),
                guarantee=round(float(Q(J*J,L)),9))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Please enable assertions')
    for n in [30,100,250,450]:
        print(json.dumps(build(n)),flush=True)
    for n in [1000,10000,100000,1000000]:
        print(json.dumps(dict(n=n,formula_only=True,ratio_upper=round((upper(n)/(12*n))**2,8))))
