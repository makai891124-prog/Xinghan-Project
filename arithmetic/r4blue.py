"""Budget filtration for true prime windows. Python 3.10+, no external libraries.

For each cost d the column is the indicator that d divides N-p.  We find the
smallest possible cap D for exact cancellation of ALL NONEMPTY small-factor
patterns. D can exceed the official cap, so this is not a proof for the task.
The primal weights and a signed witness at D-1 are checked by exact arithmetic.
The official cap is also solved in weighted least squares by exact elimination.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod
import json


def window(n,j):
    assert n%4==0 and j>=3 and j**3 < n
    primes = bytearray([1])*n
    primes[0:2] = bytes(2)
    for k in range(2,isqrt(n)+1):
        if primes[k]:
            primes[k*k::k]=bytes((n-1-k*k)//k+1)
    small=[q for q in range(2,isqrt(n)+1) if primes[q] and q**3<=n]
    patterns=Counter()
    factors={}
    columns={}
    true_prime=0
    for p in range((n+j-1)//j,(j-1)*n//j+1):
        if not primes[p]:
            continue
        true_prime+=primes[n-p]
        A=tuple(q for q in small if (n-p)%q==0)
        r=prod(A)
        factors[r]=A
        patterns[r]+=1
    for A in factors.values():
        for l in range(1,len(A)+1):
            for B in combinations(A,l):
                columns[prod(B)]=B
    return patterns,factors,columns,true_prime


def axpy(x,y,t):
    for i,v in y.items():
        z=x.get(i,0)+v*t
        if z:
            x[i]=z
        elif i in x:
            del x[i]


def eliminate(rows,costs):
    # Row-eliminate the augmented system by increasing column cost.
    live={r:({d:F(1) for d in costs if r%d==0},{r:F(1)}) for r in rows}
    pivots=[]
    for d in sorted(costs):
        candidates=[r for r,(eq,_) in live.items() if d in eq]
        if not candidates:
            continue
        r=min(candidates)
        eq,dual=live.pop(r)
        t=eq[d]
        eq={m:v/t for m,v in eq.items()}
        dual={m:v/t for m,v in dual.items()}
        for lhs,right in live.values():
            if d in lhs:
                c=-lhs[d]
                axpy(lhs,eq,c)
                axpy(right,dual,c)
        pivots.append((d,eq,dual))
    assert not live
    return pivots


def fit(pivots, target, cap):
    w={}
    for x,action,right in reversed(pivots):
        b=sum(v*target[r] for r,v in right.items())
        z=b-sum(weight*w.get(k,0) for k,weight in action.items() if k!=x)
        assert x<=cap or z==0
        if z:
            w[x]=z
    return w


def exact_cap(rows,costs,pivots):
    d,_,dual=next(t for t in reversed(pivots) if sum(t[2].values()))
    w=fit(pivots,{r:-1 for r in rows},d)
    assert max(w)==d
    assert all(1+sum(v for k,v in w.items() if x%k==0)==0 for x in rows)
    assert all(sum(v for x,v in dual.items() if x%k==0)==0 for k in costs if k<d)
    return d,w,dual


def solve_spd(G,b):
    steps=[]
    for i in sorted(b):
        eq=G.pop(i)
        t=eq[i]
        assert t>0
        eq={k:v/t for k,v in eq.items()}
        z=b[i]/t
        for a in eq:
            if a!=i:
                b[a]-=z*G[a][i]
                axpy(G[a],eq,-G[a][i])
        steps.append((i,eq,z))
    w={}
    for i,eq,z in reversed(steps):
        w[i]=z-sum(a*w.get(t,0) for t,a in eq.items())
    return w


def dual_min(rows,costs,pivots,cap):
    # At each cap, pivot rows from higher costs form a basis of linear
    # constraints on the residuals. Solve only this smaller dual problem.
    tail={d:x for d,_,x in pivots if d>cap}
    b={d:sum(x.values()) for d,x in tail.items()}
    G={d:{} for d in tail}
    for d,x in tail.items():
        for q,y in tail.items():
            if q>d:
                continue
            z=sum(t*y[a]/rows[a] for a,t in x.items() if a in y)
            if z:
                G[d][q]=G[q][d]=z
    coeff=solve_spd(G,b)
    rt={}
    for d,t in coeff.items():
        axpy(rt,tail[d],t)
    err={r:rt.get(r,F(0))/m for r,m in rows.items()}
    E=sum(rows[r]*x*x for r,x in err.items())
    assert E==sum(rt.values())
    w=fit(pivots,{r:x-1 for r,x in err.items()},cap)
    assert all(1+sum(x for d,x in w.items() if r%d==0)==err[r] for r in rows)
    assert all(sum(x for r,x in rt.items() if r%d==0)==0 for d in costs if d<=cap)
    return E,w


def slack_cap(rows,costs,pivots):
    # Lowest cap at which nonempty rows alone cost strictly less than two.
    # The complete objective ALSO counts the prime complements.
    m=len(pivots)
    def at(i):
        return dual_min(rows,costs,pivots,pivots[i][0] if i>=0 else 1)
    hi=m-1
    delta=1
    while True:
        lo=max(-1,m-1-delta)
        if at(lo)[0]>=2:
            break
        assert lo>=0
        hi=lo
        delta*=2
    while hi>lo+1:
        mid=(hi+lo)//2
        if at(mid)[0]<2:
            hi=mid
        else:
            lo=mid
    cutoff=pivots[hi][0]
    a,wa=dual_min(rows,costs,pivots,cutoff-1)
    b,wb=dual_min(rows,costs,pivots,cutoff)
    assert b<2<=a
    return dict(cap=cutoff,before=str(a),after=str(b),
                before_approx=round(float(a),8),after_approx=round(float(b),8),
                before_weights=serial(wa),after_weights=serial(wb))


def min_energy(rows,costs):
    # Normal equations M^t C M w = -M^t C 1 with row multiplicity matrix C.
    D=sorted(costs)
    G={d:Counter() for d in D}
    for r,m in rows.items():
        action=[d for d in D if r%d==0]
        for d in action:
            G[d][1]-=m
            for a in action:
                G[d][a]+=m
    G={d:{a:F(b) for a,b in eq.items()} for d,eq in G.items()}
    pivots=[]
    for d in D:
        eq=G.pop(d)
        if d not in eq:
            assert not eq
            continue
        t=eq[d]
        eq={k:v/t for k,v in eq.items()}
        for lhs in G.values():
            if d in lhs:
                axpy(lhs,eq,-lhs[d])
        pivots.append((d,eq))
    w={}
    for d,eq in reversed(pivots):
        w[d]=eq.get(1,0)-sum(a*w.get(t,0) for t,a in eq.items() if t!=1)
    residual={r:1+sum(v for d,v in w.items() if r%d==0) for r in rows}
    # A rational orthogonality certificate proves global optimality.
    assert all(sum(rows[r]*v for r,v in residual.items() if r%d==0)==0 for d in D)
    E=sum(rows[r]*v*v for r,v in residual.items())
    assert E==sum(rows[r]*v for r,v in residual.items())
    return E,w,len(pivots)


def serial(d):
    return {str(k):str(d[k]) for k in sorted(d) if d[k]}


def analyze(n,j=3):
    counts,factors,cols,primes=window(n,j)
    orders=(len(set(counts)|{1})).bit_length()-1
    oldcap=max(d for d,B in cols.items() if len(B)<=orders)
    empty=counts.pop(1,0)
    mandatory=max(r for r in counts if all(d in counts for d in cols if r%d==0))
    piv=eliminate(counts,cols)
    D,w,dual=exact_cap(counts,cols,piv)
    assert mandatory<=D<=oldcap
    official=[d for d in cols if d*d<=n]
    E,u,rank=min_energy(counts,official)
    assert (D*D<=n)==(E==0)
    return dict(N=n,j=j,rows=empty+sum(counts.values()),empty=empty,prime_complements=primes,
                nonempty_patterns=len(counts),old_degree=orders,old_cap=oldcap,
                full_cube_bound=mandatory,exact_cap=D,official_cap=isqrt(n),
                admissible_columns=len(official),rank=rank,
                extra_energy=str(E),extra_approx=round(float(E),8),
                optim_nonunit=serial(u),exact_nonunit=serial(w),
                lower_witness_row_radicals=serial(dual),
                row_radical_counts=serial(counts),
                nonempty_budget_two=slack_cap(counts,cols,piv))


def verify_report(record):
    # Does not use elimination. At each truncation, the reported rational
    # optimal weights certify both directions. The signed dual is
    # y[r] = count[r] * residual[r], A^t y = 0, sum y = E = sum(y^2 / count).
    # Thus for any allowed weights and residual v, sum y v = E and
    # sum(count * v^2) >= E, including when E=0.
    n=record['N']
    count,_,columns,p=window(n,record['j'])
    assert count.pop(1,0)==record['empty'] and p==record['prime_complements']
    assert serial(count)==record['row_radical_counts']
    def check(cap,w,e,optimal=True):
        e=F(e)
        w={int(d):F(x) for d,x in w.items()}
        assert all(d in columns and 1<d<=cap for d in w)
        residual={r:1+sum(x for d,x in w.items() if r%d==0) for r in count}
        assert sum(count[r]*x*x for r,x in residual.items())==e
        if optimal:
            dual={r:count[r]*x for r,x in residual.items()}
            assert sum(dual.values())==e
            assert all(sum(x for r,x in dual.items() if r%d==0)==0 for d in columns if d<=cap)
    check(isqrt(n),record['optim_nonunit'],record['extra_energy'])
    D=record['exact_cap']
    check(D,record['exact_nonunit'],0)
    dual={int(r):F(y) for r,y in record['lower_witness_row_radicals'].items()}
    assert all(r in count for r in dual) and sum(dual.values())!=0
    assert all(sum(y for r,y in dual.items() if r%d==0)==0 for d in columns if d<D)
    k=record['nonempty_budget_two']
    assert F(k['after'])<2<=F(k['before'])
    check(k['cap'],k['after_weights'],k['after'])
    check(k['cap']-1,k['before_weights'],k['before'])



def finite_exclusion(top=100000):
    """Exclude nonempty residuals below 2 at j=3 in a finite interval.
    For j>=3 this subwindow remains included, so the same bound holds.
    This does not resolve the unbounded quantifier or prove local GRH.
    """
    assert top>=22028 and top%4==0
    prime=bytearray([1])*(top+1)
    prime[0:2]=bytes(2)
    for k in range(2,isqrt(top)+1):
        if prime[k]:
            prime[k*k::k]=bytes((top-k*k)//k+1)
    # Bit top-p of inv equals the primality indicator of p.
    inv=int(''.join(map(str,prime)),2)
    # Independent check by trial division and direct enumeration per window.
    from bisect import bisect_left,bisect_right
    plist=[p for p in range(2,top+1) if all(p%k for k in range(2,isqrt(p)+1))]
    assert plist==[p for p in range(top+1) if prime[p]]
    stop=0
    one=packed=0
    fallback=[]
    for n in range(22028,top+1,4):
        if n>=stop:
            base=[q for q in range(3,isqrt(top)+3) if prime[q] and q**3<=n]
            next_q=next(q for q in range(base[-1]+1,isqrt(top)+3) if prime[q])
            stop=min(top+1,next_q**3)
            pairs=sorted((a*b,a,b) for a,b in combinations(base,2))
            # Geometric series whose set bits are multiples of q.
            mask={q:((1<<((stop//q+1)*q))-1)//((1<<q)-1) for q in base}
            def pattern(A):
                m=(1<<stop)-1
                for q,v in mask.items():
                    m &= v if q in A else ~v
                return m
            single={q:pattern((q,)) for q in base}
            pair={k:pattern((a,b)) for k,a,b in pairs}
            direct=[prod(q for q in base if z%q==0) for z in range(stop)]
        # Bit z is set iff n-z is a prime in the central window.
        P=(inv>>(top-n)) & ((1<<(2*n//3+1))-(1<<((n+2)//3)))
        observed=Counter(direct[n-p] for p in plist[bisect_left(plist,(n+2)//3):bisect_right(plist,2*n//3)])
        assert all((P&single[q]).bit_count()==observed[q] for q in base)
        assert all((P&pair[d]).bit_count()==observed[d] for d,_,_ in pairs)
        for k,a,b in pairs:
            if k*k<=n:
                continue
            z=(P&pair[k]).bit_count()
            if z<3:
                continue
            x=(P&single[a]).bit_count()
            y=(P&single[b]).bit_count()
            if x and y and 2*(x*y+x*z+y*z)<=x*y*z:
                # Residuals u,v,t satisfy u+v-t=1. Weighted Cauchy gives
                # x*u^2+y*v^2+z*t^2 >= 1/(1/x+1/y+1/z).
                one+=1
                break
        else:
            left={q:(P&single[q]).bit_count() for q in base}
            count=0
            for k,a,b in pairs:
                if k*k<=n:
                    continue
                z=min(left[a],left[b],(P&pair[k]).bit_count())
                count+=z
                left[a]-=z
                left[b]-=z
                if count>=6:
                    packed+=1
                    break
            else:
                data,_,cols,_=window(n,3)
                data.pop(1,0)
                assert all((P&pair[k]).bit_count()==data[k] for k,_,_ in pairs)
                assert all((P&single[q]).bit_count()==data[q] for q in base)
                E,_,_=min_energy(data,[d for d in cols if d*d<=n])
                assert E>=2
                fallback.append(dict(N=n,found_triples=count,extra_energy=str(E),extra_approx=round(float(E),8)))
    total=(top-22028)//4+1
    assert one+packed+len(fallback)==total
    return dict(lower=22028,upper=top,step=4,j=3,total=total,
                single_pair=one,greedy_six=packed,exact_fallback=fallback)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Checks require assertions enabled.')
    import sys
    if '--scan' in sys.argv:
        print(json.dumps(finite_exclusion(),indent=2))
        sys.exit(0)
    result=[analyze(n) for n in [404,22028,30000,50000,100000,262144]]
    for record in result:
        verify_report(record)
    print(json.dumps(result,indent=2))

