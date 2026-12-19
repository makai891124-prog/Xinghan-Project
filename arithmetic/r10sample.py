"""Check transfer certificates on the original interval with integer arithmetic."""
import json
from collections import Counter,defaultdict
from fractions import Fraction as F
from math import isqrt,prod
from itertools import combinations
from bisect import bisect_left,bisect_right

def primes(n):
    b=bytearray(n+1)
    for i in range(2,isqrt(n)+1):
        if b[i]==0:
            for k in range(i*i,n+1,i):b[k]=1
    return [p for p in range(2,n+1) if not b[p]]

def test(lo=22028,hi=100000):
    ps=primes(hi)
    assert ps[:4]==[2,3,5,7]
    C=Counter(); witnesses={}
    tag=[()]*(hi+1)
    j=0
    for n in range(lo,hi+1,4):
        while ps[j]**3<=n:
            q=ps[j];j+=1
            for k in range(q,hi+1,q):tag[k]+= (q,)
        rows=Counter(tag[n-p] for p in ps[bisect_left(ps,(n+2)//3):bisect_right(ps,(2*n)//3)])
        def val(*S):return rows[tuple(sorted(S))]
        def record(k,hit):
            C[k]+=1
            if k not in witnesses:witnesses[k]=[n,hit]
        pair=[]; triples=defaultdict(lambda:defaultdict(set))
        for S,m in rows.items():
            if len(S)<2 or len(S)>3 or prod(S)**2<=n:continue
            if len(S)==2:
                x,y=S
                a,b=val(x),val(y)
                if a*b:pair.append((x,y,a,b,m))
            else:
                for x in S:
                    a,b=(p for p in S if p!=x)
                    triples[x][a].add(b);triples[x][b].add(a)
        record('centers',[])
        if pair:record('pair_present',pair[0])
        f2=False
        for x,y,a,b,m in pair:
            if a*b*m >= 2*(a*b+a*m+b*m):
                record('pair_optimal_2',[x,y,a,b,m,str(F(a*b*m,a*b+a*m+b*m))]);f2=True;break
        for x,y,a,b,m in pair:
            if min(a,b,m)>=18:
                record('pair_18',[x,y,a,b,m]);assert f2;break
        choices=[]
        for S in rows:
            n0=len(S)
            if n0<2 or prod(S)**2<=n:continue
            faces=[D for d in range(1,n0+1) for D in combinations(S,d)]
            if min(rows[D] for D in faces)==0:continue
            loss=sum(F(1,rows[D]) for D in faces)
            choices.append((loss,S,set(faces)))
        choices.sort(key=lambda z:z[0])
        if not choices:raise ValueError(n)
        a,T,V=choices[0]
        k=len(T)
        if a<=F(1,2):
            record('cube_2',[T,str(1/a)])
            if not f2:record('cube_beyond_pair',[T,str(1/a)])
        else:
            found=False
            for (l,S,F1),(r,T,F2) in combinations(choices,2):
                h=sum(F(1,rows[D]) for D in F1&F2)
                if l+r+2*h<=2:
                    record('two_2',[S,T,str(4/(l+r+2*h))]);found=True;break
            if not found:record('fail',[T,str(1/a)])
        nine=None
        for x,edges in triples.items():
            if not val(x):continue
            for a,neigh in edges.items():
                if len(neigh)<3:continue
                for b,bp in combinations(sorted(neigh),2):
                    if bp not in edges[b] or not min(val(a,b),val(a,bp),val(b,bp)):continue
                    for c in sorted(neigh-{b,bp}):
                        if (x*c)**2<=n or not val(a,c):continue
                        counts=[val(a,b,x),val(a,bp,x),val(b,bp,x),val(a,c,x),val(a,b),val(a,bp),val(b,bp),val(a,c),val(x)]
                        assert min(counts)>0
                        bound=1/sum(F(i*i,m) for i,m in zip([1,1,-1,-2,-1,-1,1,2,1],counts))
                        if nine is None or bound>nine[0]:nine=(bound,(a,b,bp,c,x),counts)
        if nine:
            hit=[str(nine[0]),*nine[1:]]
            record('nine_present',hit)
            if nine[0]>=2:record('nine_bound_2',hit)
            if not f2:record('nine_without_pair_2',hit)
    allkeys=['cube_2','cube_beyond_pair','two_2','fail','centers','pair_present','pair_optimal_2','pair_18','nine_present','nine_bound_2','nine_without_pair_2']
    return {'counts':{k:C[k] for k in allkeys},'first':witnesses}
if __name__=='__main__':print(json.dumps(test(),indent=2))
