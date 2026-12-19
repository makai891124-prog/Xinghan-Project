"""Build explicit prime-row certificates. Uses no numerical optimizer."""
import json,itertools,math
from fractions import Fraction as F
from collections import defaultdict, Counter
from bisect import bisect_left,bisect_right
from r10sample import primes

def faces(s):
    return [a for j in range(1,len(s)+1) for a in itertools.combinations(s,j)]

def produce(n,R):
    options=[]
    for s in R:
        if len(s)<2 or math.prod(s)**2<=n:continue
        A=faces(s)
        if not all(a in R for a in A):continue
        G=sum(F(1,len(R[a])) for a in A)
        options.append((G,s,A))
    options.sort()
    good=[(len(a),g,s) for g,s,a in options if 2*g<=1]
    if good: selected=[min(good)[2]]
    else:
        good=[]
        for (a,s,u),(b,t,v) in itertools.combinations(options,2):
            if a+b>2:continue
            Z=set(u)&set(v)
            g=a+b+2*sum(F(1,len(R[d])) for d in Z)
            if g<=2:good.append((len(u)+len(v),g,s,t))
        if not good:raise ValueError(n)
        selected=list(min(good)[2:])
    load=Counter(a for s in selected for a in faces(s))
    power=len(selected)**2
    m={a:1 for a in load}
    loss=sum(F(k*k,m[d]) for d,k in load.items())
    while 2*loss>power:
        gain,d=max((F(k*k,m[d]*(m[d]+1)),d) for d,k in load.items() if m[d]<len(R[d]))
        loss-=gain
        m[d]+=1
    return [n,selected,sorted(p for d,k in m.items() for p in R[d][:k])]

def run():
    hi=100000
    P=primes(hi)
    tags=[()]*(hi+1)
    j=0
    for n in range(22028,hi+1,4):
        while P[j]**3<=n:
            q=P[j];j+=1
            for k in range(q,hi+1,q):tags[k]+=(q,)
        R=defaultdict(list)
        for p in P[bisect_left(P,(n+2)//3):bisect_right(P,2*n//3)]:R[tags[n-p]].append(p)
        yield produce(n,R)
if __name__=='__main__':
    for row in run():print(json.dumps(row,separators=(',',':')))
