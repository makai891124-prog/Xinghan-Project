"""Check a contracted dual in the free incidence model. All coordinates integral in eta/(64 J)."""
from collections import Counter
from itertools import combinations
from fractions import Fraction as Q
import math, json

def build(n,J):
    assert 2 <= J <= n-6
    e=64*J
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
    step=e-64
    y=[new((j+2)*step) for j in range(J)]
    z={}
    m=0
    while t >= (J+5)*e:
        nxt=new(-t+step)
        for j in range(J):
            val=t+32-x[y[j]]
            if m+j not in z:z[m+j]=new(val)
            assert x[z[m+j]]==val
            R(3,u,y[j],z[m+j])
            R(-3,nxt,y[j],z[m+j])
        t-=step
        u=nxt
        m+=1
    assert (J+4)*e<=t<(J+5)*e
    tail=0
    while t>-x[d]:
        t1=max(-x[d],t-e//8)
        nxt=d if t1==-x[d] else new(-t1)
        v=new((t+e//32)//2)
        w=new(t+e//32-x[v])
        R(3*J,u,v,w)
        R(-3*J,nxt,v,w)
        t=t1
        u=nxt
        tail+=1
    assert u==d and tail<=8*(J+5)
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
    assert L<=46*J+3*(3*J+2*m*J+4*J+2*m+6*tail*J)
    # Direct ceiling inequalities avoid summing many rational denominators.
    copies=Counter()
    for h,count in Counter(map(abs,c.values())).items():
        r=(2*h*L+J*J-1)//(J*J)
        assert 2*h*L<=r*J*J<2*h*L+J*J
        copies[(h,r)]+=count
    dual=sum((Q(k*h*h,r*J*J) for (h,r),k in copies.items()),Q())
    assert 0<dual<=Q(1,2)
    rows=sum(r*k for (h,r),k in copies.items())
    assert 72*n*n<=rows<2*Q(L,J)**2+len(c)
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
    return dict(n=n,J=J,bulk=m,tail=tail,axes=len(x),labels=len(c),norm=str(Q(L,J)),
                necessary=72*n*n,sufficient=rows,ratio=round(rows/(72*n*n),7),
                guarantee=round(float(1/dual),9))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Please enable assertions')
    for n,J in [(30,2),(100,5),(1000,10),(4000,16)]:
        print(json.dumps(build(n,J)),flush=True)
