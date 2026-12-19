"""Exact verification of twelve-row profile and one-column cuts. No floating point."""
from fractions import Fraction as Q
from itertools import combinations, product, combinations_with_replacement
from collections import Counter
from pathlib import Path
from math import prod
from r15end import isp
import json
types=((1,0),(2,0),(2,1),(3,2),(3,3),(4,3),(4,4),(4,5),(4,6))
def table():
    # total 12, 1..4 full cliques, at most one nonextremal row
    flags=[]
    for b in range(1,5):
        for d in range(13-b):
            for t in [0,1,2,3,4,6,7]:
                s=12-b-d-int(t!=0)
                if s<0:continue
                rows=[0]*s+([t] if t else [])+[5]*d+[8]*b
                k,e=zip(*(types[i] for i in rows))
                a=sum(i*i for i in k);f=sum(i*i for i in e);g=sum(i*j for i,j in zip(k,e))
                det=a*f-g*g
                assert det>0
                x=Q(g*sum(e)-f*sum(k),det);y=Q(g*sum(k)-a*sum(e),det)
                T=12+x*sum(k)+y*sum(e)
                if T<2:continue
                allowed=[]
                # u optional row hits, v triangle/star hits, w clique hits
                for u,v,w in product(range(int(types[t][1]>0)+1),range(d+1),range(b+1)):
                    h=u+v+w
                    if h<2:continue
                    m=u*types[t][0]+4*(v+w)
                    n=u*types[t][1]+3*v+6*w
                    res=h-Q(f*m*m-2*g*m*n+a*n*n,det)
                    assert res>=0
                    if (h+x*m+y*n)**2 <= (T-2)*res:
                        assert v>=1 and w>=1
                        allowed.append((u,v,w))
                # Count true columns exactly once. Their row sums must be e_t, 3d, 6b.
                stages={(0,0,0)}
                for _ in range(6*b):
                    stages |= {(i+u,j+v,l+w) for i,j,l in stages for u,v,w in allowed
                               if i+u<=types[t][1] and j+v<=3*d and l+w<=6*b}
                ok=(types[t][1],3*d,6*b) in stages
                flags.append((s,t,d,b,str(T),allowed,ok))
    assert len(flags)==17
    print('Rows with aggregate price >= 2:',len(flags))
    for s,t,d,b,T,allowed,ok in flags:
        if ok:print((s,types[t] if t else None,d,b), T,allowed)
        if ok:
            assert b<4 and (b!=3 or d<=3) and (b!=2 or d<=4)
            if b==1: assert not t and 3<=d<=5
    return flags

def partition(n):
    for j in range(1,n+1):
        for parts in combinations_with_replacement(range(1,n+1),j):
            if sum(parts)==n: yield parts

def costs():
    kept=[]
    for mult in partition(4):
        for counts in product((1,2,3),repeat=4+len(mult)):
            if sum(counts)!=7:continue
            cost=sum(Q(k*k,m) for k,m in zip((1,1,1,1)+mult,counts))
            if cost<=10: kept.append((mult,counts,Q(36)/(8+cost)))
    assert len(kept)==5
    assert all(t[:4]==(1,1,1,1) for _,t,_ in kept)
    assert max(v for _,_,v in kept)==Q(27,13)
    assert max(v for a,_,v in kept if a!=(4,) and a!=(2,2))==Q(72,35)
    for rec in kept:print(rec)

def witnesses():
    for (n,A),price in zip(json.loads(Path(__file__).with_name('r18cases.json').read_bytes()),(Q(27,13),Q(72,35))):
        assert len(A)==len(set(p for p,a in A))==12 and n%4==0 and n>22027
        low=A[0][1]; high=[a[-1] for p,a in A[1:5]]
        assert all(A[i+1][1][:-1]==[x for x in low if x!=low[i]] for i in range(4))
        assert [a[0] for p,a in A[5:9]]==low
        m=Counter(high);r=Counter(a[0] for p,a in A[9:])
        assert m.keys()==r.keys()
        c=[2]+[-1]*4+[1]*4+[Q(m[a[0]],r[a[0]]) for p,a in A[9:]]
        assert sum(c)==6 and 36==price*sum(q*q for q in c)
        # Evaluate the sparse dual vector and solve the independent primal system by elimination.
        rows=[];dual=Counter()
        for j,(p,a) in enumerate(A):
            assert n<=3*p<=2*n and isp(p) and p+prod(a)==n
            assert len(a)==len(set(a)) in (2,4) and all(isp(x) for x in a)
            tag=[x for x in a if x**3<=n]
            assert tag
            row=set()
            for k in range(len(tag)+1):
                for b in combinations(tag,k):
                    x=prod(b)
                    if x*x<=n:
                        row.add(x)
                        dual[x]+=c[j]
            rows.append(row)
        assert dual[1]==6 and all(dual[k]==0 for k in dual if k!=1)
        cols=sorted(set.union(*rows)-{1})
        M=[[Q(x in row) for x in cols]+[price*q/6-1] for row,q in zip(rows,c)]
        j=0
        for i in range(len(cols)):
            a=next((a for a in range(j,12) if M[a][i]),None)
            if a is None:continue
            M[j],M[a]=M[a],M[j]
            M[j]=[v/M[j][i] for v in M[j]]
            for a in range(12):
                if a!=j:M[a]=[v-M[a][i]*w for v,w in zip(M[a],M[j])]
            j+=1
        assert all(not any(row) for row in M[j:])
        print('center',n,'column rank',j,'exact minimum',price)
if __name__=='__main__':
    assert __debug__
    table()
    costs()
    witnesses()

