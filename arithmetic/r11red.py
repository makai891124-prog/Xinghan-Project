"""Rational certificate for r11red.md. Python 3.9+, no dependencies.
Run python r11red.py. All assertions are exact. Displayed decimals are rounded.
"""
from fractions import Fraction as F
from functools import lru_cache


def e(n):
    return F(n, 1_000_000)


N = 32
d = e(5000)
x, X = e(328319), e(328320)
a, A = e(90700), e(124990)
b, B = e(125010), e(156600)
c, C = e(171800), e(186000)
half = F(1, 2)
limit = F(1, 3) - d
assert a < A < b < B < c < C < x < X < limit
assert max(A+B, A+C, 2*B) < limit
assert min(x+a+b, x+a+c, x+b+b, x+c) > half
assert max(X+A, X+B) < half

scale = 10**12


def floorq(t):
    return F((t * scale).__floor__(), scale)


def ceilq(t):
    return -floorq(-t)


@lru_cache(maxsize=None)
def logbounds(r):
    assert r >= 1
    z = (r-1)/(r+1)
    lower = 2*sum(z**j/j for j in range(1, 10, 2))
    return floorq(lower), ceilq(lower + 2*z**11/(11*(1-z*z)))


def delta(t):
    assert t > 2*d
    return ceilq(2/(t-d)*logbounds(t/(t-2*d))[1])


def grid(l, h):
    return [(l+(h-l)*i/N, l+(h-l)*(i+1)/N) for i in range(N)]


def check(name, l, h, r, R, y, Y, mult, lam, cap):
    t0, t1 = 1-X-h-R, 1-x-l-r
    s0, s1 = 1-X-Y, 1-x-y
    assert y < Y < limit and x+y > half
    assert min(s0, t0) > F(1, 3)
    assert 2*d < min(s0, t0)/2
    assert t1/3 < y < Y < 2*t0/3
    if name == "AB":
        assert mult == 2 and t1/2 < y
        assert s0 > 2*h+R and s0 > 2*R and s1 < 2*(l+r) and 2*l > R
    elif name == "AC":
        assert mult == 1 and t1/2 < y
        assert s1 < 3*r and s0 > 2*R and s1-r < 3*l and s0-R > 2*h
    else:
        assert name == "BB" and mult == 2 and Y < t0/2
        assert s1 < 4*l and s0 > 3*h and h < 2*l
    upper = mult*sum(delta(1-X-v)*logbounds(v/u)[1] for u,v in grid(y,Y))
    loss = F(0)
    for u, U in grid(l,h):
        for v, V in grid(r,R):
            t, T = 1-X-U-V, 1-x-u-v
            if name == "BB":
                ratio = Y*(T-y-d)/(y*(T-Y-d))
            else:
                ratio = (Y-d)*(T-y)/((y-d)*(T-Y))
            w = floorq(2/(T-d)*logbounds(ratio)[0]) - delta(t)
            assert w > 0
            loss += max(0,lam-w)*logbounds(U/u)[1]*logbounds(V/v)[1]
    bound = (upper+loss)/(lam*logbounds(h/l)[0]*logbounds(R/r)[0])
    print(name, "cost %.10f loss %.10f bound %.10f < %s" %
          (float(upper),float(loss),float(bound),cap))
    assert bound < cap
    return cap


p = check("AB", a,A,b,B,e(240270),e(260050),2,F(".780"),F(".341"))
q = check("AC", a,A,c,C,e(227790),e(235690),1,F(".310"),F(".485"))
r = check("BB", b,B,b,B,e(171690),e(179230),2,F(".273"),F(".541"))
assert p < half and q < half and r+F(".6")*p < F(".755")
print("incompatible:", r+F(".6")*p, "<", F(".755"))



def audit_blue():
    """Rebuild the .985 test on UNORDERED cells, with exact rational arithmetic."""
    band = lambda n: F(n, 10_000)
    dd = band(150)
    def debit(t):
        return 4*dd/((t-dd)*(t-2*dd))
    betas = []
    lhs = F(0)
    positive = 0
    step = band(10)
    x0, x1 = band(3182), band(3183)
    assert x1+F(2,3) < 1-dd
    for i in range(610,1240,10):
        u = band(i)
        U = u+step
        t0, t1 = 1-x1-U, 1-x0-u
        assert x0+t0/3 > half and x1-u < t0/2 and 1-2*x1 > F(1,3)
        betas.append(8*(x1-U-t1/3)/(t1-dd)**2-debit(t0))
        for j in range(i,1240,10):
            v = band(j)
            V = v+step
            if x0+u+v <= half or V >= 2*u:
                continue
            t0, t1 = 1-x1-U-V, 1-x0-u-v
            lo = max(band(2730),t1/2,1-x0-2*(u+v))
            hi = min(band(3170),2*t0/3,1-x1-3*(U+V)/2)
            w = 8*(hi-lo)/(t1-dd)**2-debit(t0)
            if w <= 0:
                continue
            assert t0/3 > band(1445) and t1/2 < band(2500)
            positive += 1
            lhs += step**2*w/(U*V)/(2 if i==j else 1)
    rhs = sum(debit(1-x1-band(j+1))/j for j in range(2730,3170))
    assert positive == 930 and min(betas) > F(".0078")
    assert lhs > F(".06996") and rhs < F(".06770")
    print("blue .985, unordered cells", positive, "beta", float(min(betas)))
    print("lower", float(lhs), "upper", float(rhs), "gap", float(lhs-rhs))


audit_blue()



def audit_reflect():
    """Rebuild the .980 test on UNORDERED cells, with exact rational arithmetic."""
    band = lambda n: F(n, 10_000)
    dd = band(200)
    def debit(t):
        return 4*dd/((t-dd)*(t-2*dd))
    betas = []
    lhs = F(0)
    positive = 0
    step = band(10)
    x0, x1 = band(3132), band(3133)
    assert x1+F(2,3) < 1-dd
    for i in range(610,1340,10):
        u = band(i)
        U = u+step
        t0, t1 = 1-x1-U, 1-x0-u
        if i < 1090:
            assert x0+t0/3 > half and x1-u < t0/2 and 1-2*x1 > F(1,3)
            betas.append(8*(x1-U-t1/3)/(t1-dd)**2-debit(t0))
        for j in range(i,1340,10):
            v = band(j)
            V = v+step
            if x0+u+v <= half or V >= 2*u:
                continue
            t0, t1 = 1-x1-U-V, 1-x0-u-v
            lo = max(band(2600),t1/2,1-x0-2*(u+v))
            hi = min(band(3120),2*t0/3,1-x1-3*(U+V)/2)
            w = 8*(hi-lo)/(t1-dd)**2-debit(t0)
            if w <= 0:
                continue
            assert t0/3 > band(1340) and t1/2 < band(2500)
            positive += 1
            lhs += step**2*w/(U*V)/(2 if i==j else 1)
    rhs = sum(debit(1-x1-band(j+1))/j for j in range(2600,3120))
    assert min(betas) > F(".0244")
    assert lhs > F(".11850") and rhs < F(".10634")
    print("blue .980, unordered cells", positive, "beta", float(min(betas)))
    print("lower", float(lhs), "upper", float(rhs), "gap", float(lhs-rhs))


audit_reflect()

def audit_star():
    import json
    from pathlib import Path
    from itertools import combinations
    from math import prod
    from collections import Counter
    from functools import lru_cache
    @lru_cache(maxsize=None)
    def isprime(n):
        # Odd trial division, independent of r11star.py's prime table.
        from math import isqrt
        return n >= 3 and n%2==1 and all(n%k for k in range(3,isqrt(n)+1,2))
    document = json.loads((Path(__file__).resolve().parent/"r11star.json").read_text(encoding="utf-8-sig"))
    n = 10**12
    assert document['N'] == n
    pset=set()
    mass = Counter()
    for label,sign,records in document["entries"]:
        assert sign != 0 and len(records)==8*abs(sign)
        for p,*tail in records:
            factors = label+tail
            assert len(factors)%2 == 0 and len(set(factors))==len(factors)
            assert prod(factors)==n-p and all(isprime(q) for q in factors)
            assert p not in pset and n < 3*p <= 2*n and isprime(p)
            pset.add(p)
            visible = [q for q in factors if q*q*q<=n]
            assert sorted(visible)==sorted(label)
            for k in range(len(visible)+1):
                for selected in combinations(visible,k):
                    d=prod(selected)
                    if d*d<=n:
                        mass[d]+=1 if sign>0 else -1
    assert len(pset)==128 and mass[1]==16 and all(not c for d,c in mass.items() if d>1)
    print("star", len(pset), "mass", mass[1], "energy", F(mass[1]**2,len(pset)))

def audit_constants():
    d = F(".020")
    kappa = F(".0105")
    qlow = F(".18")
    xmax = F(".3133")
    tmin = 1-F(".134")-xmax
    Bmin = F(1,6)-F(".134")
    Bmax = F(1,6)-F(".109")
    Cmin, Cmax = F(".25")+Bmin/4, F(".25")+Bmax/4
    assert d*(tmin-d)/(2*(tmin-2*d)) < kappa
    assert 2*Cmin-xmax > qlow
    assert xmax-Cmin < F(".056")
    assert F(".014") < Bmin/2-F(".0001")
    assert F(".013") > kappa and F(".0108") > kappa
    assert Bmin-F(".011") > 2*kappa
    assert Cmax+F(".008") < xmax
    assert Cmin-F(".008") > F(1,6)+Bmax
    assert F(2,3)+Bmin/2-2*xmax > 0
    assert F(1,6)-3*Bmax/2-F(".016") > 0
    assert F(".2555")-Bmax/4 > qlow and F(".2445")+3*Bmax/4 < xmax
    assert F(".1")-60*F(".0005") > F(".05")
    print("reflection constants verified")


audit_constants()
audit_star()



def audit_dynamic():
    """Rebuild the .978 test on UNORDERED cells, with exact rational arithmetic."""
    band = lambda n: F(n, 10_000)
    dd = band(220)
    def debit(t):
        return 4*dd/((t-dd)*(t-2*dd))
    betas = []
    lhs = F(0)
    positive = 0
    step = band(5)
    x0, x1 = band(3112), band(3113)
    assert x1+F(2,3) < 1-dd
    for i in range(600,1350,5):
        u = band(i)
        U = u+step
        t0, t1 = 1-x1-U, 1-x0-u
        if i < 1030:
            assert x0+t0/3 > half and x1-u < t0/2 and 1-2*x1 > F(1,3)
            betas.append(8*(x1-U-t1/3)/(t1-dd)**2-debit(t0))
        for j in range(i,1350,5):
            v = band(j)
            V = v+step
            if x0+u+v <= half or V >= 2*u:
                continue
            t0, t1 = 1-x1-U-V, 1-x0-u-v
            lo = max(band(2550),t1/2,1-x0-2*(u+v))
            hi = min(band(3110),2*t0/3,1-x1-3*(U+V)/2)
            w = 8*(hi-lo)/(t1-dd)**2-debit(t0)
            if w <= 0:
                continue
            assert t0/3 > band(1350) and t1/2 < band(2500)
            positive += 1
            lhs += step**2*w/(U*V)/(2 if i==j else 1)
    rhs = sum(debit(1-x1-band(j+1))/j for j in range(2550,3110))
    assert min(betas)>F(".03506")
    assert positive == 5545 and lhs>F(".12965") and rhs<F(".12603")
    print("dynamic .978, unordered cells", positive, "beta", float(min(betas)))
    print("lower", float(lhs), "upper", float(rhs), "gap", float(lhs-rhs))


audit_dynamic()

def audit_dynamic_constants():
    d, k = F(".022"), F(".01155")
    left, right = F(".18"), F(".3113")
    A, a = F(".135"), F(".103")
    blo, bhi = F(1,6)-A, F(1,6)-a
    clo, chi = F(".25")+blo/4, F(".25")+bhi/4
    gamma, eta = F(".0001"), F(".0005")
    m, e, radius = F(".00585"), F(".00825"), F(".008")
    Hmin, Hmax = blo/2-gamma, bhi/2-gamma
    tmin = 1-A-right
    assert d*(tmin-d)/(2*(tmin-2*d)) < k
    assert 2*clo-right > left and right-clo < F(".056")
    assert F(".014") < Hmin and F(".013") > k
    assert radius + m < Hmin and 2*m > k
    assert min(2*e,2*Hmin,e+Hmin-2*m) > k
    assert 2*Hmin-e > 2*k
    assert m+e < F(".0142")
    assert clo-m-e > F(1,6)+bhi
    assert chi+m+e < right
    assert F(2,3)+blo/2-2*right > 0
    assert F(1,6)-3*bhi/2-2*(m+e) > 0
    assert clo-Hmax-m > left and chi+Hmax+m < right
    assert F(".1")-60*eta > F(".05")
    print("dynamic .978 reflection constants verified")


audit_dynamic_constants()

