"""Independent exact one-anchor checks on all 19,494 central windows."""
import json
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations
from math import isqrt
from bisect import bisect_left,bisect_right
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
    return energy



def primes_to(n):
    s=bytearray([1])*(n+1)
    s[0:2]=bytes(2)
    for p in range(2,isqrt(n)+1):
        if s[p]:s[p*p::p]=bytes((n-p*p)//p+1)
    return [i for i,b in enumerate(s) if b]

def run(n0=22028,n1=100000):
    prime=primes_to(n1)
    tags=[()]*(n1+1)
    j=0
    failed=[]
    min_anchors=Counter()
    noedge=0
    noedge_example=None
    weakest=None
    passed=Counter()
    attempted=0
    for n in range(n0,n1+1,4):
        while prime[j]**3<=n:
            x=prime[j];j+=1
            for u in range(x,n1+1,x):tags[u]+=(x,)
        H=Counter(tags[n-p] for p in prime[bisect_left(prime,(n+2)//3):bisect_right(prime,2*n//3)])
        pairs={S:m for S,m in H.items() if len(S)==2 and (S[0]*S[1])**2>n}
        score=Counter()
        for (x,y),m in pairs.items():
            score[x]+=m;score[y]+=m
        def rank(x):
            a=H[x,];b=score[x]
            return (a*b/(a+b),x)
        best=Q(-1)
        for x in sorted(score,key=rank,reverse=True):
            if H[x,]<2:continue
            attempted+=1
            e=optimum({**pairs,(x,):H[x,]})
            if e>best:best=e
            if e>=2:
                passed[x]+=1
                if not weakest or e<weakest[0]:weakest=(e,n,x,H[x,],sorted([a,b,t] for (a,b),t in pairs.items()))
                break
        if best>=2:
            min_anchors[1]+=1
            continue
        nodes=[x for x in sorted(score,key=rank,reverse=True) if H[x,]]
        def anchor(U):
            return optimum({**pairs,**{(x,):H[x,] for x in U}})
        upper=anchor(nodes) if nodes else 0
        if upper<2:
            failed.append([n,str(upper)])
            continue
        found=False
        for k in range(2,len(nodes)+1):
            for U in combinations(nodes,k):
                e=anchor(U)
                if e>=2:
                    if all(tuple(sorted((a,b))) not in pairs for a,b in combinations(U,2)):
                        noedge+=1
                        if noedge_example is None:noedge_example=[n,k,U,str(e)]
                    min_anchors[k]+=1
                    found=True
                    break
            if found:break
        assert found
    e,n,x,s,L=weakest
    return dict(least=sorted(min_anchors.items()),nonadjacent_found=noedge,independent_example=noedge_example,total=len(range(n0,n1+1,4)),passed=sum(passed.values()),per_anchor=sorted(passed.items()),
                failed=failed,attempted=attempted,minimum_found=dict(E=str(e),N=n,x=x,s=s,pairs=L))
if __name__=='__main__':
    if not __debug__:raise ValueError('assertions disabled')
    print(json.dumps(run(),separators=(',',':')))
