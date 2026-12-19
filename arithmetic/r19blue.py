"""Exact integer certificate for the two triangular kernels in r19blue.md.

Only the finite inequalities are checked. No sieve estimate is inferred from
numerical samples.
"""
from fractions import Fraction as F
from math import isqrt


def ceildiv(a, b):
    return -((-a)//b)


def certify(n=200):
    a = F('.175')
    grid = [a+(F(1,3)-a)*i/n for i in range(n+1)]
    x = grid[1:]
    unit = 10**7
    scale = unit**2
    mass = [(v-u)/u*F('1.00001') for u,v in zip(grid,x)]
    m = [isqrt(int(scale*t))+1 for t in mass]
    assert all(m[i]**2 > mass[i]*scale for i in range(n))
    def pair(i,j):
        if x[i]+x[j] <= F('.4999'):
            return 0, 0
        radius = F(m[i]*m[j],1)/(1-x[i]-x[j]-F('.0002'))
        r = ceildiv(radius.numerator, radius.denominator)
        return r, r-m[i]*m[j]

    blocks = [[pair(i,j) for j in range(n)] for i in range(n)]
    k = [[r for r,e in row] for row in blocks]
    e = [[v for r,v in row] for row in blocks]
    gamma = scale*135//1000
    floor = scale*8//1000
    budget = [scale-gamma*int(t>F('.3249')) for t in x]

    # Fixed integer iterations merely choose a witness.
    sign = [1 if t>F('.287') else -1 for t in x]
    d = [[k[i][j]-sign[i]*sign[j]*e[i][j] for j in range(n)] for i in range(n)]
    f = [scale]*n
    def action(row):
        return sum(v*u for v,u in zip(row,f))
    for _ in range(25):
        next_f = [action(row)//b for row,b in zip(d,budget)]
        mx = max(next_f)
        f = [(v*scale)//mx for v in next_f]
        assert min(f)>0
    w = [ceildiv(action(row),v) for row,v in zip(k,f)]
    slack = [b-floor-r for b,r in zip(budget,w)]
    assert min(slack)>0
    print('min diagonal allowance', min(slack), '/', scale)

    # Lower Schur complements by outward-rounded entries and a diagonal
    # deduction of the number of remaining coordinates.
    for i in range(n):
        e[i][i] += slack[i]
    pivots = []
    for i in range(n):
        p = e[i][i]
        assert p>0
        pivots.append(p)
        for j in range(i+1,n):
            r = e[i][j]
            for l in range(j,n):
                e[j][l] -= ceildiv(r*e[i][l],p)
            e[j][j] -= n-1-i
    print('min lower Schur pivot',min(pivots),'/',scale)
    return w, f


def other_checks():
    t = F(1,3)
    assert (1+t+F('.0001'))/(1-t-F('.35')-F('.0001'))+F('.001')<F('4.23')
    r = (t-F('.3249'))/F('.3249')
    assert F('4.23')*r < F('.11')
    assert (F('1.000001')/(1-2*t-F('.0001'))<1/(1-2*t-F('.0002')))
    assert (F('1.000001')/(1-F('.4999')-F('.0001'))<1/(1-F('.4999')-F('.0002')))
    b,c,margin=F('.2499'),F('.1665'),F('.00001')
    inflate = F('1.0002')
    assert inflate*(1-F('.0001')) > F('1.000001')
    assert inflate*(c+margin)/b < F('.668')
    assert (inflate*(F('.175')+margin)-c*F('.99999'))/b < F('.035')
    assert F('.818')**2/F('.85')+F('.188')**2/F('.17')+F('.0001')**2/F('.001')<1
    assert F('.332')**2<F('.824')*F('.134')
    assert F('.818')**2>F('.668') and F('.188')**2>F('.035')
    assert F('.332')**2>F('.11')


if __name__ == '__main__':
    certify()
    other_checks()
    print('all checks passed')

