"""Independent check via trial division, histograms and a recursive budget search."""
import math,sys,json
from collections import Counter
from fractions import Fraction
from pathlib import Path

def trial(n):
    out=[]
    j=2
    while j*j<=n:
        if n%j==0:
            out.append(j)
            while n%j==0:n//=j
        j+=1
    if n>1:out.append(n)
    return out
def row(N,primes=None,factors=None):
    axes=[j for j in range(2,47) if j**3<=N and N%j and trial(j)==[j]]
    if primes is None:
        rows=[trial(N-p) for p in range((N+2)//3,2*N//3+1) if trial(p)==[p]]
        labels=Counter(math.prod(q for q in r if q**3<=N) for r in rows)
    else:
        from bisect import bisect_left,bisect_right
        P=primes[bisect_left(primes,(N+2)//3):bisect_right(primes,2*N//3)]
        d=math.prod(axes)
        labels=Counter(math.gcd(factors[N-p],d) for p in P)
    labels.pop(1,None)
    assert all(labels[q]>0 for q in axes)
    C=sum(labels.values())
    def rec(i,k,ab):
        yield sum(m for t,m in labels.items() if math.gcd(k,t)==1),k,ab
        for j in range(i,len(axes)):
            if k*axes[j]>math.isqrt(N):break
            yield from rec(j+1,k*axes[j],ab+[axes[j]])
    m,d,chosen=min(rec(0,1,[]))
    z=[]
    for q in axes:
        if d%q:
            b=sum(v for t,v in labels.items() if t%q==0 and math.gcd(t,d)==1)
            k=sum(v for t,v in labels.items() if t%q==0)
            z.append((Fraction(b*b,k),q,b,k))
    g,q,b,k=max(z)
    return [N,C,m,chosen,q,b,k,math.prod(axes)],g/m,d
def main():
    if not __debug__:raise RuntimeError("enable assertions")
    goal=json.loads(Path(__file__).with_name("r20empty.json").read_bytes())
    examples=goal["records"]+[goal[k][1] for k in ("fewest","guaranteed","smallest_fraction")]
    for ent in examples:assert row(ent[0])[0]==ent
    print("6 independent trial-division tables passed",flush=True)
    if '--full' not in sys.argv:return
    primes=[n for n in range(2,66667) if trial(n)==[n]]
    factors=[math.prod(trial(n)) for n in range(66667)]
    b=[];cnt=Counter()
    for n in range(22028,100001,4):
        f,g,d=row(n,primes,factors)
        cnt[d]+=1
        b.append((f,g))
    assert sorted(cnt.items())==list(map(tuple,goal['chosen']))
    assert len(b)==19494 and min(r[2] for r,g in b)==38
    assert min(g for r,g in b)==Fraction(1024,17303)
    assert min(Fraction(r[2],r[1]) for r,g in b)==Fraction(39,679)
    print("all 19494 histograms and cost minima passed")
if __name__=="__main__":main()
