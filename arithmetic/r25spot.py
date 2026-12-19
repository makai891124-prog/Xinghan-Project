from itertools import combinations
import sys,math,json
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
if not __debug__:raise RuntimeError('No -O')
from r24eighteen import D,rows,rel
from r25tau import minimum
l=json.loads((D/'r25tau.json').read_bytes())['small']
hits=[]
for n,t in l:
    c,q=rows(n)
    g=set(rel(n,c,q))
    assert t==minimum(c,g)[0]
    v=set().union(*map(set,g))
    # independent brute force
    assert min(sum(c[p] for p in v if p not in s)+sum(c[p*r] for p,r in g if p in s and r in s) for j in range(len(v)+1) for s in combinations(v,j))==t
    triples=[T for T in combinations(q,3) if c[math.prod(T)] and (T[0]*T[1])**2>n]
    if any(all(c[p]>=1+(p in A and p in B) for p in set(A+B)) for A,B in combinations(triples,2)):
        hits.append(n)
assert len(l)==75 and hits==[25256,27656,32032]
print('75 small checked',len(l),'8 hits',len(hits),hits[:10])
