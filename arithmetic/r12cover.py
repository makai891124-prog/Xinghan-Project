"""Second pass through all centers left by the eight-row test.
Independent sieve and exact disjoint-row certificates; stdlib only."""
from math import isqrt,prod
from bisect import bisect_left,bisect_right
from itertools import combinations
from collections import Counter,defaultdict
from pathlib import Path
from functools import lru_cache
import json
def primes(H):
    p=bytearray(H+1);ps=[]
    for i in range(2,H+1):
        if not p[i]:
            ps.append(i)
            if i*i<=H:p[i*i::i]=bytes([1])*((H-i*i)//i+1)
    return ps

def run(misses):
    H=max(misses)
    ps=primes(H)
    tag=[()]*(H+1); j=0
    count=Counter(); gaps=[];examples={}
    for N in misses:
        while ps[j]**3<=N:
            q=ps[j];j+=1
            for n in range(q,H+1,q):tag[n]+=(q,)
        S=defaultdict(list)
        for k in range(bisect_left(ps,(N+2)//3),bisect_right(ps,2*N//3)):
            p=ps[k]
            S[tag[N-p]].append(p)
        # Independently recheck that no missed center has an 8-pack.
        cand=[]
        for T in S:
            if len(T)!=3 or (T[0]*T[1])**2<=N or not all((q,) in S for q in T):continue
            assert len(S[T])==1 and prod(T)==N-S[T][0]
            need={q for q in T if len(S[(q,)])==1}
            assert all(need&V for V in cand)
            cand.append(need)
        # Pick at most 6 disjoint 3-row packets, giving 1/3 each.
        sets=[]
        for T in S:
            if len(T)<2:continue
            for k in range(1,len(T)):
                if (T[0]*T[k])**2>N and T[:k] in S and T[k:] in S:
                    sets.append((T[:k],T[k:],T))
        sets.sort(key=lambda t:min(len(S[s]) for s in t),reverse=True)
        pack=[]; used=set()
        for A,B,C in sets:
            while min(len(S[s]) for s in (A,B,C)) and len(pack)<6:
                a,b,c=(S[t].pop() for t in (A,B,C))
                assert not used&{a,b,c} and len({a,b,c})==3
                used.update([a,b,c])
                assert A+B==C and (min(A)*min(B))**2>N
                pack.append([a,b,c])
            if len(pack)==6:break
        count[len(pack)]+=1
        if len(pack)!=6:gaps.append(N)
        if len(pack) not in examples:examples[len(pack)]=[N,pack]
    return dict(centers=len(misses),count=dict(count),misses=len(gaps),examples=examples),gaps
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    d=Path(__file__).parent
    out,missing=run(list(map(int,(d/'r12miss.txt').read_text().splitlines())))
    print(json.dumps(out,indent=2))
    (d/'r12left.txt').write_text(''.join(str(n)+'\n' for n in missing),encoding='ascii')
