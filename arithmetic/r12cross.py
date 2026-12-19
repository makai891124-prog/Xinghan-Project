"""Exact finite checks for r12cross.md. No prime-distribution claim is tested."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import prod

def interval(*factors):
    return (prod(F(x, 1000) for x, _ in factors),
            prod(F(y, 1000) for _, y in factors))

def check_intervals():
    d, t = (750,800), (570,620)
    y, yp, z, v = (615,620), (605,610), (965,970), (1015,1020)
    a, b, c, e = (770,780), (790,800), (810,820), (800,810)
    rows = {
        "single": interval(d,t), "triple": interval(d,d,d),
        "odd 1": interval(yp,v,v), "odd 2": interval(y,z,v),
        "odd 3": interval(y,z,yp), "even 1": interval(a,b,c,v),
        "even 2": interval(a,b,c,e), "even 3": interval(e,t),
    }
    for name, (lo, hi) in rows.items():
        assert lo > F(35,100) > F(103,300)
        assert hi < F(65,100) < F(2,3)
        if name in ("single","triple"):
            assert F(1) - hi > F(45,100)
            assert F(103,100) - lo < F(66,100)
    assert F(v[0],1000)**3 > F(103,100)
    assert F(47,100)*F(1005,1000)**4 < F(48,100)
    print("8 normalized complement ranges and section 12 box bounds OK")

def check_template():
    numerators = [3,6,6,9,9,9,12,12]
    labels = "05 06 07 12 15 25 056 057 067 126 127 145 146 156 157 167 234 235 237 247 256 257 267 345 347 357 456".split()
    coeffs = [-6,3,3,-3,3,3,3,3,-6,1,2,1,-1,-1,-3,1,1,1,-2,-1,-3,-1,2,-2,1,1,1]
    assert len(labels) == len(set(labels)) == len(coeffs) == 27
    assert sum(c*c for c in coeffs)==181 and sum(map(abs,coeffs))==59
    mass=defaultdict(int)
    for label, c in zip(labels,coeffs):
        idx=tuple(map(int,label))
        exponent = sum(F(numerators[i],47) for i in idx)
        assert exponent >= F(23,100)
        v_exp = 1 - exponent - (F(335,1000) if len(label)==2 else 0)
        assert v_exp > F(335,1000) > F(1,3)
        for size in range(len(idx)+1):
            for subset in combinations(idx,size):
                if 2*sum(numerators[i] for i in subset)<47:
                    mass[subset]+=c
    assert {key:value for key,value in mass.items() if value} == {():1}
    print("27 labels, all affordable columns, exponent and weight bounds OK")

def check_constants():
    delta=F(1,10**6)
    assert 1/(20*17*delta)>2941
    assert 170*17*delta < F(3,1000)
    assert 93+F(466,40)<105
    assert 3*17*delta < F(1,120)
    # e^(1/3 - .003) > 1.3, e^.003 < 2. This is a rational
    # upper bound for the major-arc zero sum after dividing by m.
    tail=2*10**105*F(10,13)**2940/(1-F(10,13))
    assert tail<F(1,10**110)
    assert 2- F(5,2)*F(13,18) == F(7,36)
    assert 14+F(5,2)*F(7,9)*1000 < 2000
    assert 14-1000*F(7,36)+2 < -50
    print("Density exponents and zero-sum geometric tail OK")

if __name__=="__main__":
    check_intervals()
    check_template()
    check_constants()

