"""Check the clipped-cost lower bound on all central windows, via integer arithmetic.
No assertion about LocalGRH or eventual distribution is made here. Python 3.10+.
"""
from collections import Counter
from bisect import bisect_left,bisect_right
from math import isqrt
from fractions import Fraction as F
import json

def scan(top=100000):
    if not __debug__:
        raise RuntimeError("Requires Python assertions enabled.")
    assert top>=22028 and top%4==0
    # Use trial division to avoid reusing the sieve from the prior scan.
    primes=[n for n in range(2,top+1) if all(n%d for d in range(2,isqrt(n)+1))]
    stop=0
    samples=[]
    trials=[F(1,10),F(1,5),F(1,4),F(1,3),F(1,2),F(1),F(2)]
    successes=Counter()
    failures=[]
    count=0
    for n in range(22028,top+1,4):
        count+=1
        if n>=stop:
            base=[p for p in primes if 2<p and p**3<=n]
            stop=min(top+1,primes[len(base)+1]**3)
            # The window primes are odd and n is even, so 2 is never present.
            labels=[tuple(q for q in base if z%q==0) for z in range(stop)]
        Z=Counter(labels[n-p] for p in primes[bisect_left(primes,(n+2)//3):bisect_right(primes,2*n//3)])
        M=Counter()
        S=Counter()
        size=0
        for A,v in Z.items():
            if len(A)==1:
                S[A[0]]=v
            elif len(A)>1 and (A[0]*A[1])**2>n:
                assert A[0]**6>n
                for q in A:
                    M[q]+=v
                size+=v
        for c in trials:
            a,b=c.numerator,c.denominator
            loss=sum(max(0,b*M[q]-a*S[q]) for q in M)
            if loss+2*(b+2*a)<=size*b:
                successes[str(c)]+=1
        # Every breakpoint of the positive-part sum is an eligible trial.
        pairs=[(M[q],S[q]) for q in M if S[q]]
        def floor(a,b):
            assert a>0 and b>0
            return F(size*b-sum(max(0,b*M[q]-a*S[q]) for q in M),b+2*a)
        best,a,b=max((floor(a,b),a,b) for a,b in pairs+[(1,1)])
        if best<2 or n in (22028,30000,50000,100000):
            sample=dict(N=n,mixed=size,c=str(F(a,b)),lower_bound=str(best),
                incidences=dict(sorted(M.items())),solos=dict(sorted(S.items())))
            (failures if best<2 else samples).append(sample)
    return dict(lower=22028,upper=top,step=4,j=3,total=count,by_fixed_multiplier=dict(sorted(successes.items())),
        variable_multiplier_successes=count-len(failures),unresolved_by_this_bound=failures,samples=samples)


def sparse(samples):
    """Exact scan of all rows for each specified large N with O(max(samples)) bytes."""
    top=max(samples)
    prime=bytearray([1])*(top+1)
    prime[0:2]=bytes(2)
    for q in range(2,isqrt(top)+1):
        if prime[q]:
            prime[q*q::q]=bytes((top-q*q)//q+1)
    results=[]
    for n in samples:
        assert n%4==0 and n>=22028
        lo=(n+2)//3
        hi=(2*n)//3
        # Complement z and p=n-z are both odd. In the state vector, zero
        # denotes no label, 1..253 the index of a unique prime label, 254
        # multiple thin and 255 multiple non-thin. At the second label the
        # smallest pair is known and all later tests are more expensive.
        state=bytearray(hi-lo+1)
        base=[1]+[q for q in range(3,isqrt(n)+1,2) if prime[q] and q**3<=n]
        assert len(base)<254
        S=[0]*len(base)
        M=[0]*len(base)
        size=0
        for i,q in enumerate(base[1:],1):
            a=(lo+q-1)//q
            for z in range((a|1)*q,hi+1,2*q):
                if not prime[n-z]:
                    continue
                u=z-lo
                tag=state[u]
                if tag==0:
                    state[u]=i
                    S[i]+=1
                elif tag==255:
                    continue
                elif tag==254:
                    M[i]+=1
                else:
                    S[tag]-=1
                    if (q*base[tag])**2>n:
                        assert base[tag]**6>n
                        M[tag]+=1
                        M[i]+=1
                        size+=1
                        state[u]=254
                    else:
                        state[u]=255
        assert state.count(254)==size
        assert all(state.count(i)==S[i] for i in range(1,len(base)))
        assert all(M[i]*base[i]<=n for i in range(1,len(base)))
        num_loss=sum(max(0,2*m-s) for m,s in zip(M,S))
        floor=F(2*size-num_loss,4)
        assert floor>=2
        ratios=[F(m,s) for m,s in zip(M,S) if m and s]
        # Ratios are exact and n-dependent. The fixed-c bound requires
        # no positivity assumption on any individual solo frequency.
        assert ratios
        item=dict(N=n,total_window_primes=prime.count(1,lo,hi+1),mixed=size,
           solo_total=sum(S),mixed_incidence_total=sum(M),
           uncovered_incidences=sum(m for m,s in zip(M,S) if not s),
           largest_covered_ratio=str(max(ratios)),
           overload_at_half=str(F(num_loss,2)),floor_at_half=str(floor),
           fixed_margin=2*size-num_loss-8,
           labels=base[1:],solos=S[1:],incidences=M[1:])
        results.append(item)
    return results


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Requires Python assertions enabled.")
    print(json.dumps(dict(central=scan(),large=sparse([22028,30000,50000,100000,10**6,
         1048576, 1984320, 10**7, 2**24, 30030000, 10**8])),indent=2))
