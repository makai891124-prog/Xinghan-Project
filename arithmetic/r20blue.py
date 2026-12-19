"""Exact checks for the finite signed kernel in r20blue.md.

The last coordinate represents all designated primes. The code verifies
integer witnesses and scalar inequalities, not the analytic hypotheses.
"""

from fractions import Fraction as F
from math import isqrt


def ceildiv(x, y):
    return -((-x)//y)


def main():
    a, delta, threshold = F('.175'), F('.0005'), F('.49995')
    n, scale = 300, 10**14
    grid = [a+(F(1,3)-a)*i/n for i in range(n+1)]
    b = grid[1:]
    masses = [F('1.00001')*(v-u)/u for u,v in zip(grid,b)]
    m = [1+isqrt(int(scale*x)) for x in masses]+[100000]
    assert all(m[i]**2 > scale*masses[i] for i in range(n))
    assert m[n]**2*10000 == scale
    indices = range(n+1)

    def entry(i,j):
        if i>j:
            i,j=j,i
        prod = m[i]*m[j]
        if i==n:
            return 6*prod, 5*prod
        if j==n:
            k = F(prod)/ (F('.5')-b[i])
            r = ceildiv(k.numerator, k.denominator)
            return r,r-prod
        use = b[i]+b[j]+2*delta>threshold
        k = F(prod)/(1-b[i]-b[j]-2*delta-F('.00006')) if use else F(0)
        r = ceildiv(k.numerator, k.denominator)
        # Multiply by 50 below, so the rank-one subtraction is exact.
        return r,F(r-int(use)*prod)-F('.06')*prod

    pairs = [[entry(i,j) for j in indices] for i in indices]
    R = [[50*r for r,e in row] for row in pairs]
    E = [[int(50*e) for r,e in row] for row in pairs]
    assert all(E[i][j]==50*pairs[i][j][1] for i in indices for j in indices)
    p = 50*scale
    budget = [p-p*134//1000*int(v>F('.32445')) for v in b]+[3*p//4]
    sigma = [1 if v>F('.2875') else -1 for v in b]+[1]
    trial = [[R[i][j]-sigma[i]*sigma[j]*E[i][j] for j in indices] for i in indices]
    f = [scale]*(n+1)
    for _ in range(25):
        x = [sum(r*u for r,u in zip(row,f))//v for row,v in zip(trial,budget)]
        mx = max(x)
        f = [r*scale//mx for r in x]
        assert min(f)>0
    w = [ceildiv(sum(r*u for r,u in zip(row,f)),v) for row,v in zip(R,f)]
    slack = [v-p*4//1000-r for v,r in zip(budget,w)]
    assert min(slack)>0 and min(w)>=0
    print('minimum allowance:',min(slack),'/',p)

    # Work in the upper triangle. The diagonal deduction n-i compensates
    # for all entrywise rounding errors, including signed off-diagonals.
    for i in indices:
        E[i][i] += slack[i]
    pivots = []
    for i in indices:
        v = E[i][i]
        assert v>0
        pivots.append(v)
        for j in range(i+1,n+1):
            q = E[i][j]
            for k in range(j,n+1):
                E[j][k] -= ceildiv(q*E[i][k],v)
            E[j][j] -= n-i
    print('minimum certified pivot:',min(pivots),'/',p)

    x, b0, a0, b1 = F(1,3),F('.2499'),F('.16610'),F('.32445')
    broad = (F('.4999')-a)/2
    assert a0+x+delta < threshold and a+b1+delta == threshold
    assert x+delta+broad<threshold
    # Includes the enlarged marked moduli and small-prime cutoff in 6.1-6.2.
    z, s = F('0.0000002'), F('.00001')
    assert s+188*z < F('.00005')
    assert s+threshold+94*z < F('.5')
    assert s+F('.4167')+F('.50001')+94*(F('.0005')+z)<1
    assert s/z-2 == 48 and F(8,3)**48>10**15
    assert (1+x+2*delta+F('.00005'))/(1-x-2*a-F('.00005'))+F('.001')<F('4.23')
    r = (x-b1)/b1
    assert F('4.23')*(r-r**2/2+r**3/3)<F('.3385')**2
    assert F('.3385')**2<F('.86')*F('.1335')
    assert F('.0355')**2<F('.0064')*F('.20')
    assert F('2.000002')/(1-x-2*a-F('.00005'))<F('2.53')**2
    # Both ratios increase with their price arguments, so test the lower endpoints.
    assert 1+F('.00001') < (1-2*a-2*delta-F('.00005'))/(1-2*a-2*delta-F('.00006'))
    assert 1+F('.00001') < (F('.50005')-a)/(F('.5')-a)
    # Leave room for the relative loss in the marked lower bounds in (17).
    lower = 1-F('.0000001')
    upper = 1+F('.0000000001')
    assert upper / (lower*(1-F('.0001'))) < F('1.0002')
    assert upper > F('.99999')
    def leverage(t):
        return F('1.0002')*(t+F('.00001'))/b0
    assert leverage(a0)<F('.816')**2
    assert leverage(a)-F('.99999')*a0/b0<F('.190')**2
    assert leverage(delta)<F('.046')**2
    assert leverage(broad)*F('.0001')<F('.0081')**2
    assert (F('.816')**2/F('.99')+F('.190')**2/F('.13')
            +F('.046')**2/F('.06')+F('.0081')**2/F('.02')) < 1
    print('all checks passed')


if __name__=='__main__':
    main()

