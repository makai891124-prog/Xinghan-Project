"""Independent search for violations of the truncated-density construction.

Use integer coordinates divided by a common integer q. Domain and branch
tests are exact, even within one tick of A/4, A/2, A, h=0 or h=1.
Only the readings use numerical logarithms. No nonstandard packages.
"""
from decimal import Decimal, localcontext
from functools import lru_cache
from math import log, log1p, ulp
from random import Random
from time import perf_counter


def probe(a, q, rng, samples=0, complete=False, precise=False):
    assert a >= 30*q
    cast = Decimal if precise else float
    def ln(x):
        return x.ln() if precise else log(x)

    A = cast(a)/q
    half = cast(1)/2
    c0 = cast(2)/ln(cast(2))
    delta0 = c0*ln(1+A/40)/A
    E = 1/(1+half*delta0)
    c = E*c0

    @lru_cache(maxsize=50000)
    def integral(i,j):
        # D is zero above a/(2q); clip the endpoints on a half-grid.
        low, high = 2*i, min(2*j,a)
        if high <= low:
            return cast(0)
        ratio = cast(high-low)/(40*q+low)
        return c * (ln(1+ratio) if precise else log1p(ratio))

    delta = integral(0,a)/A
    tol = A*Decimal('1e-102') if precise else 256*ulp(6*A)
    assert 0 < delta < c/20 <= c0/20 < cast(145)/1000
    assert 0 < E < 1 and abs(E-(1-delta/2)) <= tol
    assert abs(delta-E*delta0) <= tol

    @lru_cache(maxsize=30000)
    def G(i):
        if i > a:
            return 2*cast(i-a)/q
        return delta*cast(i)/q-integral(0,i)

    def p(i,j):
        return integral(i,max(i,2*j))

    @lru_cache(maxsize=30000)
    def b(i):
        return p(i,i)/2

    @lru_cache(maxsize=30000)
    def H(i):
        return G(i)-3*b(i)-half*(cast(min(i,q))/q)

    @lru_cache(maxsize=30000)
    def S(i):
        if i>0:
            return 2*A+4*cast(i)/q
        return 2*A+2*cast(i)/q-E-2*b(-i)+G(-i)

    @lru_cache(maxsize=30000)
    def P(i,j):
        assert -a <= i <= j <= a
        if j<=0:
            return -E
        if i>0:
            s=i+j
            return 2*cast(s)/q+G(s)-p(s,i)-p(s,j)
        t,r=-i,max(0,i+j)
        return -b(t)+p(t,min(j,t))+2*cast(r)/q+H(r)

    counts = dict.fromkeys(('forced','seen','+++','-++','--+'),0)
    worst = cast(0)

    def record(key,err,coords):
        nonlocal worst
        counts[key]+=1
        worst=max(worst,err)
        if err > tol:
            raise ArithmeticError((key,a,q,coords,err,tol))

    def pair(i,j):
        if i>j:
            i,j=j,i
        if i+j>a:
            record('forced',abs(P(i,j)-(S(i)+S(j)-6*A)),(i,j))
        elif i+j<=0:
            record('seen',abs(P(i,j))-E,(i,j))

    def triple(i,j,k):
        i,j,k=sorted((i,j,k))
        assert -a<=i and k<=a and 0<i+j+k<=q
        key='+++' if i>0 else ('-++' if j>0 else '--+')
        total = 6*A+(P(i,j)+P(j,k)+P(i,k))-(S(i)+S(j)+S(k))
        record(key,abs(total)-E,(i,j,k))

    if complete:
        for i in range(-a,a+1):
            for j in range(i,a+1):
                pair(i,j)
                for k in range(max(j,1-i-j),min(a,q-i-j)+1):
                    triple(i,j,k)
    else:
        def around(vals,lo=0,hi=a):
            return sorted({v+d for v in vals for d in (-1,0,1)
                           if lo<=v+d<=hi})
        cuts=around((0,q,a//4,a//2,a-q,a,20*q))
        for t in cuts:
            assert b(t) <= E+tol
            for y in cuts+around((t//2,a-t)):
                pair(-t,y)
                pair(t,y)
                pair(-t,-y)
        for h in (1,q//2,q-1,q):
            triggers=around((a//2-h,a//4-h,a-h))
            for t in cuts+triggers:
                s=t+h
                for y in around((h,t,s//2,t//2,a//4,s-a//4,a),
                                max(0,s-a), min(a,s)):
                    triple(-t,y,s-y)
                for u in around((0,a//4,a//2,a-s),0,a-s):
                    triple(-t,-u,s+u)
                triple(h//3,h//3,h-2*(h//3))
        for _ in range(samples):
            pair(rng.randint(-a,a),rng.randint(-a,a))
            h=rng.choice((1,q,rng.randint(1,q)))
            if h>=3:
                i=rng.randint(1,h-2)
                j=rng.randint(1,h-i-1)
                triple(i,j,h-i-j)
            t=rng.choice((rng.randrange(a+1),rng.randrange(q),
                          a//4+rng.randint(-q,q),a//2+rng.randint(-q,q),
                          a-rng.randrange(q)))
            s=t+h
            y=rng.randint(max(0,s-a),min(a,s))
            triple(-t,y,s-y)
            if s<=a:
                u=rng.randint(0,a-s)
                triple(-t,-u,s+u)
    assert min(counts.values())>0
    print(f'A={A:.10g} checks={sum(counts.values())} '
          f'max_excess={worst:.3e} tol={tol:.3e}')
    return counts


def main():
    start=perf_counter()
    rng=Random(191002)
    total={}
    def run(*args,**kwargs):
        for k,n in probe(*args,rng=rng,**kwargs).items():
            total[k]=total.get(k,0)+n
    run(180,6,complete=True)
    run(127,4,complete=True)
    q=10**7
    for a in (30*q+1,40*q,80*q+1,93*q+7,999*q+3,13000*q+1):
        run(a,q,samples=1800)
    with localcontext() as ctx:
        ctx.prec=116
        q=10**20
        for a in (30*q,30*q+1,40*q-1,80*q+1,10**32+3,10**60+1):
            run(a,q,samples=24,precise=True)
    print(total,'total',sum(total.values()),'PASS',f'{perf_counter()-start:.2f}s')


if __name__=='__main__':
    main()
