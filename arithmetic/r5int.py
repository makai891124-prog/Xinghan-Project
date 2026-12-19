"""Independent integer checker. Input = products of the over-budget sets.
Outputs = signed multiplicities per row (one coefficient per label radical).
No rational arithmetic, optimizer, or generator imports.
"""
import json
from math import isqrt, lcm
from collections import Counter
from pathlib import Path
from bisect import bisect_left,bisect_right

def check():
    if not __debug__: raise RuntimeError('enable assertions')
    source=Path(__file__).with_name('r5cube.json')
    rows=json.loads(source.read_bytes())['certificates']
    assert [e[0] for e in rows]==list(range(22028,100001,4))
    primes=[]
    for n in range(2,100001):
        for p in primes:
            if p*p>n:
                primes.append(n)
                break
            if n%p==0:break
        else: primes.append(n)
    rad=[1]*100001
    size=[0]*100001
    step=0
    out=[]
    for n,targets,bound in rows:
        while primes[step]**3<=n:
            p=primes[step]
            for y in range(p,100001,p):
                rad[y]*=p
                size[y]+=1
            step+=1
        desired=Counter()
        for d in targets:
            assert rad[d]==d and d*d>n
            for a in range(2,d+1):
                if d%a==0:desired[a]+=(-1)**size[a]
        H=Counter(rad[n-p] for p in primes[bisect_left(primes,(n+2)//3):bisect_right(primes,2*n//3)])
        assert all(H[a]>0 for a in desired)
        scale=lcm(*(H[a] for a in desired))
        weights={a:desired[a]*(scale//H[a]) for a in desired}
        sm=sum(v*H[a] for a,v in weights.items())
        sq=sum(v*v*H[a] for a,v in weights.items())
        assert sm==-scale*len(targets) and 0<2*sq<=sm*sm
        # Each allowed nonunit d is in this range and squarefree.
        # Its incidence is exactly divisibility of the row radical.
        for d in range(2,isqrt(n)+1):
            assert sum(v*H[a] for a,v in weights.items() if a%d==0)==0
        num,den=map(int,bound.split('/') if '/' in bound else (bound,1))
        assert num*sq==den*sm*sm and den>0
        out.append([n,sm,sq,[[a,H[a],weights[a]] for a in sorted(weights)]])
    return dict(columns=['N','sum','sum_sq','nonzero [radical,frequency,integer per row]'],rows=out)
if __name__=='__main__': print(json.dumps(check(),separators=(',',':')))
