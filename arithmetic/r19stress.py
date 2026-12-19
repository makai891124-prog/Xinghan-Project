"""Stress the proposed single and pair readings, using their raw formulas.

Sign, price and slab decisions are exact integer tests on a common grid.
This is a falsification search, not a proof over real coordinates.
"""
from decimal import Decimal, localcontext
from functools import lru_cache
from math import log1p, ulp
from random import Random
from time import perf_counter


def stress(scale, a, trials, rng, full=False, decimal=False):
    number = Decimal if decimal else float
    den = number(scale)
    A = number(a)/den
    c = number(1)/20
    logone = (lambda x: (1+x).ln()) if decimal else log1p
    ell = logone(A)/A
    tail = number(1)/(1+A)
    delta = 2*c*(ell-tail)
    E = 1-delta/2
    tol = (Decimal('1e-63') * A if decimal else 256*ulp(6*A))
    assert A >= 30 and 0 < E < 1
    stats = {k: [0, None, None] for k in ('forced','seen','+++','-++','--+')}

    @lru_cache(None)
    def g(i):
        return c*(1/(1+number(i)/den)-tail)

    @lru_cache(None)
    def G(i):
        t = number(i)/den
        return 2*c*(t*ell-logone(t))

    @lru_cache(None)
    def H(i):
        r = number(i)/den
        return G(i)-r*g(i)-min(r,number(1))/2

    @lru_cache(None)
    def S(i):
        x = number(i)/den
        return 2*A+4*x if i>0 else 2*A+2*x-E+G(-i)

    @lru_cache(maxsize=20000)
    def P(i,j):
        assert -a <= i <= j <= a
        if j <= 0:
            return -E
        if i > 0:
            s = number(i+j)/den
            return 2*s+(G(i+j) if i+j<=a else 2*(s-A))
        y,t = number(j)/den,number(-i)/den
        return 2*max(y-t,0)+g(-i)*(2*min(y,t)-t)+H(max(i+j,0))

    def check(key, value, point):
        st = stats[key]
        st[0] += 1
        if st[1] is None or value > st[1]:
            st[1:] = value, point
        if value > tol:
            raise AssertionError((key, a, scale, point, value, tol))

    def pair(i,j):
        if i+j > a:
            check('forced', abs(P(i,j)-(S(i)+S(j)-6*A)), (i,j))
        if i+j <= 0:
            check('seen', abs(P(i,j))-E, (i,j))

    def triple(i,j,k):
        assert -a <= i <= j <= k <= a and 0 < i+j+k <= scale
        v = 6*A + (P(i,j)+P(i,k)+P(j,k)) - (S(i)+S(j)+S(k))
        typ = '+++' if i>0 else ('-++' if j>0 else '--+')
        check(typ, abs(v)-E, (i,j,k))

    if full:
        for i in range(-a,a+1):
            for j in range(i,a+1):
                pair(i,j)
                for k in range(max(j,1-i-j), min(a,scale-i-j)+1):
                    triple(i,j,k)
    else:
        # In each slab use breakpoints, their immediate neighbors, and
        # interior values. Include both t+h=A and the h=1 face.
        edge = (0,1,2,scale-1,scale,scale+1,a-scale-1,a-scale,
                a-scale+1,a-2,a-1,a)
        for i in edge:
            for j in edge:
                pair(*sorted((i,j)))
                pair(-i,j)
                pair(*sorted((-i,-j)))
        for h in (1,2,scale//2,scale-1,scale):
            for t in edge + (a-h-1,a-h,a-h+1):
                s=t+h
                for y in (0,1,h-1,h,h+1,t-1,t,t+1,s//2,s-1,a-1,a):
                    if 0<=y<=a and 0<=s-y<=a:
                        triple(*sorted((-t,y,s-y)))
                for u in (0,1,scale-1,scale,a-s-1,a-s):
                    if 0<=u and s+u<=a:
                        triple(*sorted((-t,-u,s+u)))
                triple(*sorted((h//3,h//3,h-2*(h//3))))
        for _ in range(trials):
            pair(*sorted((rng.randint(-a,a),rng.randint(-a,a))))
            h = rng.choice((1,scale,scale-1,rng.randint(1,scale)))
            t = rng.choice((a-rng.randrange(scale),rng.randrange(scale),
                            rng.randint(0,a),a-h))
            low, high = max(1,t+h-a),min(t+h-1,a)
            if low<=high:
                y = rng.choice((low,high,rng.randint(low,high)))
                triple(*sorted((-t,y,t+h-y)))
            if t+h<=a:
                u = rng.randint(0,a-t-h)
                triple(*sorted((-t,-u,t+u+h)))
            if h>=3:
                i=rng.randint(1,h-2)
                j=rng.randint(1,h-i-1)
                triple(*sorted((i,j,h-i-j)))
    assert all(v[0]>0 for v in stats.values())
    worst = max(v[1] for v in stats.values())
    print(f'A={A!s:<28} tests={sum(v[0] for v in stats.values()):7d} '
          f'max_excess={float(worst):.2e} tol={float(tol):.2e}')
    return {k: v[0] for k,v in stats.items()}


def main():
    start=perf_counter()
    rng=Random(190020)
    counts={}
    def run(*args, **kwargs):
        for k,v in stress(*args,rng=rng,**kwargs).items():
            counts[k]=counts.get(k,0)+v
    run(6,180,0,full=True)
    run(4,127,0,full=True)
    for a in (30_000_001,32_133_333,100_000_000,997_111_111):
        run(10**6,a,1500)
    with localcontext() as ctx:
        ctx.prec=76
        for a in (30*10**18,30*10**18+1,10**23+5,10**42+13):
            run(10**18,a,100,decimal=True)
    print(counts, 'PASS', f'{perf_counter()-start:.2f}s')


if __name__=='__main__':
    main()
