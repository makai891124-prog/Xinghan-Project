"""Integer tests for orientation and for the sharp coefficient-oscillation formula."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd,isqrt
from collections import Counter
from pathlib import Path
import json,re

def read_tables():
    root=Path(__file__).resolve().parent
    def part(f,name):
        p=(root/'lean'/f) if (root/'lean').is_dir() else root/('r8lib' if f.startswith('Front') else 'r7lib')/f
        return p.read_text(encoding='utf8').split('def '+name+' :',1)[1].split('![',1)[1].split(']',1)[0]
    def sets(f,k):return [set(map(int,t.split(','))) for t in re.findall(r'\{([0-9,]+)\}',part(f,k))]
    def nums(f,k):return [int(x) for x in part(f,k).split(',')]
    rows=sets('BlueScalar.lean','row')
    c=nums('BlueScalar.lean','sign')
    cols=sets('BlueSharp.lean','col')
    p=nums('BlueSharp.lean','price')
    b=nums('FrontTable.lean','offset')
    assert len(rows)==len(c)==27 and len(cols)==len(b)==len(p)==35
    U=[[i for i,x in enumerate(cols) if x<=r] for r in rows]
    assert sum(c)==1 and sum(map(abs,c))==59
    assert sum(abs(q)*len(I) for q,I in zip(c,U))==282
    assert all(sum(q for q,I in zip(c,U) if k in I)==0 for k in range(35))
    trials=[]
    for i in range(11):
        a=Q(10-i,590)
        d=Q(i,1410)
        W=[[a*p[k]+d*(b[k]-(1 if q>0 else -1))/2 for k in range(35)] for q in c]
        E=max(abs(1+sum(w[k] for k in u)) for w,u in zip(W,U))
        D=max(abs(W[i][k]-W[j][k]) for i in range(27) for j in range(27) for k in U[i] if k in U[j])
        assert E==a and D==d and 59*E+141*D==1
        trials.append([str(E),str(D)])
    return dict(exposure=282,frontier=trials)

def optimum(freq):
    # Solve (A^T M A)v = -A^T M 1 on the pivot columns.
    # Zero columns and dependent columns are allowed.
    C=sorted(set().union(*freq))
    ind={k:i for i,k in enumerate(C)}
    l=len(C)
    mat=[[0]*(l+1) for _ in C]
    for U,m in freq.items():
        for x in U:
            a=mat[ind[x]]
            for y in U:a[ind[y]]+=m
            a[-1]-=m
    cols=[]
    prev=1
    for i in range(l):
        if not mat[i][i]:continue
        cols.append(i)
        a=mat[i]
        p=a[i]
        for j in range(i+1,l):
            b=mat[j]
            for k in range(i+1,l+1):
                b[k]=(p*b[k]-b[i]*a[k])//prev
            b[i]=0
        prev=p
    w=[Q(0)]*l
    for i in reversed(cols):
        w[i]=(mat[i][-1]-sum((w[j]*mat[i][j] for j in range(i+1,l)),Q(0)))/mat[i][i]
    check=Counter()
    tot=Q(0)
    energy=Q(0)
    for U,m in freq.items():
        r=1+sum(w[ind[x]] for x in U)
        for x in U:check[x]+=m*r
        tot+=m*r
        energy+=m*r*r
    assert tot==energy and all(s==0 for s in check.values())
    return str(energy)

def full_tags(n,q):
    rows=[]
    for y in range((n+2)//3,2*n//3+1):
        if gcd(y,n)>1:continue
        cols=[1]
        for x in q:
            if (n-y)%x==0:
                cols.extend([x*d for d in cols if (x*d)**2<=n])
        if len(cols)>1:rows.append((y,tuple(cols[1:])))
    return rows

def scan(n):
    prim=bytearray(b'\x01')*n
    prim[0:2]=b'\0\0'
    for p in range(2,isqrt(n-1)+1):
        if prim[p]:
            prim[p*p:n:p]=b'\0'*len(range(p*p,n,p))
    win=bytearray(int(n<=3*p<=2*n and prim[p]) for p in range(n))
    q=[x for x in range(3,n) if prim[x] and x**3<=n]
    edges=[(x,y,x*y) for x,y in combinations(q,2) if (x*y)**2>n]
    def support(d):
        return [n-d*r for r in range((n+3*d-1)//(3*d),2*n//(3*d)+1) if prim[r] and n<r**3]
    A={d:support(d) for d in q+[z for _,_,z in edges]}
    rows=full_tags(n,q)
    exact={}
    missing=Counter()
    aggregate=Counter()
    good=0
    best={}
    for h in range(n):
        if gcd(h,n)!=1:continue
        B={d:sum(win[(h*y)%n] for y in J) for d,J in A.items()}
        valid=False
        top=Q(0)
        deg=Counter()
        m=0
        for x,y,z in edges:
            u,v,t=B[x],B[y],B[z]
            if not u*v*t:continue
            deg[x]+=t
            deg[y]+=t
            m+=t
            bot=u*v+v*t+t*u
            if u*v*t>=2*bot:valid=True
            if h in (1,n-1):
                e=Q(u*v*t,bot)
                if e>top:
                    top=e
                    best[str(h)]=dict(pair=[x,y],counts=[u,v,t],floor=str(e))
        bound=Q(m*m,m+sum(Q(d*d,B[x]) for x,d in deg.items())) if m else Q(0)
        aggregate['dual' if bound>=2 else 'single_only' if valid else 'unresolved']+=1
        if h in (1,n-1):best.setdefault(str(h),dict(floor='0')).update(used=m,dual=str(bound))
        if valid:good+=1
        else:
            missing[h%8]+=1
            if h in (1,n-1): best.setdefault(str(h),dict(floor='0'))
        if bound<2 or h==1:
            exact[str(h)]=optimum(Counter(U for y,U in rows if win[(h*y)%n]))
            assert Q(exact[str(h)])>=bound
        if h==n-1:assert sum(B.values())==0
    assert good+sum(missing.values())==n//2
    fails={h:e for h,e in exact.items() if Q(e)<2}
    return dict(full=dict(solved=len(exact),actual=exact['1'],passed=n//2-len(fails),failed=fails),N=n,units=n//2,aggregate=dict(aggregate),passed=good,unresolved=n//2-good,
        unresolved_mod8={str(k):v for k,v in sorted(missing.items())},controls=best,groups=len(edges),
        candidates=sum(map(len,A.values())))
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable Python assertions")
    print(json.dumps(dict(transfer=read_tables(),sample=scan(32768)),separators=(',',':')))

