"""All 19,494 centres.  Deterministic, nonnegative answer, empty path cost <= log(N)/2."""
import itertools,math,json,sys
from fractions import Fraction as Q
from collections import Counter
Nmax=100000
small=[p for p in range(3,47,2) if all(p%d for d in range(2,math.isqrt(p)+1))]
prime=bytearray(b'\1')*(Nmax+1)
prime[0]=prime[1]=0
for p in range(2,math.isqrt(Nmax)+1):
    if prime[p]:
        prime[p*p::p]=bytes(1+(Nmax-p*p)//p)
reversed_primes=int(''.join(map(str,prime)),2)
hit={q:((1<<((1+Nmax//q)*q))-1)//((1<<q)-1) for q in small}
def combine(s):
    ans=0
    for q in s:ans|=hit[q]
    return ans
options=sorted((math.prod(s),s,combine(s)) for k in range(1,4)
  for s in itertools.combinations(small,k) if math.prod(s)**2<=Nmax)
assert 3*5*7*11>math.isqrt(Nmax)
def calc():
    wins=Counter(); nonsingle=[]; best=None; full=None; worst=None;rows=[]
    for N in range(22028,Nmax+1,4):
        A=[q for q in small if q**3<=N and N%q]
        maxq=A[-1]
        lo=(N+2)//3
        window=(reversed_primes>>(Nmax-N)) & ((1<<(2*N//3+1))-(1<<lo))
        live=window & combine(A)
        count=live.bit_count()
        covered=used=0; chosen=()
        for d,s,mask in options:
            if d*d>N:break
            if s[-1]>maxq or N%d==0 or math.gcd(N,d)!=1:continue
            k=(mask&live).bit_count()
            if k>covered:covered=k;chosen=s;used=mask
        residual=live&~used
        m=count-covered
        assert covered>0 and m>0 and m==residual.bit_count()
        require=1;hist=[]
        for q in A:
            if (live&hit[q]&~combine(a for a in A if a!=q)):require*=q
            else:nonsingle.append([N,q])
            k=(live&hit[q]).bit_count()
            b=(residual&hit[q]).bit_count()
            if b:hist.append((Q(b*b,k),q,b,k))
        assert require**2>N
        gain,extra,num,den=max(hist)
        wins[math.prod(chosen)]+=1
        entry=[N,count,m,list(chosen),extra,num,den,require]
        if N in (22028,23276,100000):rows.append(entry)
        if best is None or m<best[0]:best=(m,entry)
        if full is None or Q(m,count)<full[0]:full=(Q(m,count),entry)
        if worst is None or gain/m<worst[0]:worst=(gain/m,entry)
    assert sum(wins.values())==19494
    return dict(centres=sum(wins.values()),missing=len(nonsingle),examples=nonsingle[:5],
        fewest=best,smallest_fraction=[str(full[0]),full[1]],guaranteed=[str(worst[0]),worst[1]],
        records=rows,chosen=sorted(wins.items()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError("enable assertions")
    print(json.dumps(calc()))

