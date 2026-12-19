"""Integer and rational certificate for r12red.md; Python standard library only."""

from fractions import Fraction as Q

h = 20
U = 100000
d, x0, x1, A, C, Y0, Y1 = 2500, 30820, 30830, 6400, 13800, 25200, 30810
k0, k1 = U - x1, U - x0
scale = 10**18


def F(t):
    return (4*d*U*scale)//(t*(t-2*d))+1


def K(i, j):
    c0, c1 = i+j, i+j+2*h
    if c0+x0 <= U//2 or j+h >= 2*i or i+h >= 2*j:
        return 0
    t0, t1 = k0-c1, k1-c0
    lo = max(6*Y0, 3*t1, 6*(k1-2*c0))
    hi = min(6*Y1, 4*t0, 6*k0-9*c1)
    score = (8*(hi-lo)*U*scale)//(6*(t1-d)**2)-F(t0)
    return max(score, 0)*h*h//(2*(i+h)*(j+h))


assert (C-A) % h == 0 and U-x1-5*C > 0
lhs = sum(K(i, j) for i in range(A, C, h) for j in range(A, C, h))
rhs = sum(F(k0-y-1)//y+1 for y in range(Y0, Y1))
print("bridge / 10^18:", lhs, rhs)
assert lhs > rhs

# Reflected intervals. Work in units of 10^-5 throughout.
third = Q(U, 3)
m, k, g = 630, 1255, 335
assert Q(d, 2)*(1 + Q(d*d, 54200*(54200-2*d))) < k
assert 2*m > k and 1400-100 > k and 2*790-1400 >= 100
assert 790+m <= 1424
assert 2*(1424-k) > g and 4*g > 2*m
assert 1900-m >= 1260 > k
radii = [m+i*1424-g*i*(i+1)//2 for i in range(4)]
print("parent radii / 10^5:", radii, "children:", max(radii)+1424)
for i in range(A, C, h):
    # Endpoint checks of affine inequalities. A maximum of several
    # affine forms occurs at an endpoint, and each stated lower bound
    # follows separately from a specified member of that maximum.
    for a in [i, i+h]:
        B, low = third/2-a, third-a
        middle = U//4+B/4
        if i < 11700:
            H = 1900
            center = max(middle, (x1+low)/2, low+1270)
            assert center-1260 >= low and center+1260 < x1
        else:
            H = 1424
            center = middle
            assert center-max(radii)-H >= low
            assert center+max(radii)+H < x1
        assert 2*center-x1 >= low and x0-center > 790
        assert x1-middle < 5200
        assert 2*middle-H > U//2+9
        assert 2*center+H < U//2+B-9
        assert 2*third+B/2-2*x1-3*H > 0
print("reflection inequalities verified")


# Section 9: the same bridge with a fixed interior interval.
h = 20
d, x0, x1, A, C, Y0, Y1 = 2600, 30720, 30730, 6400, 13900, 25200, 30710
k0, k1 = U - x1, U - x0
assert (C-A) % h == 0
lhs = sum(K(i, j) for i in range(A, C, h) for j in range(A, C, h))
rhs = sum(F(k0-y-1)//y+1 for y in range(Y0, Y1))
print("bridge at 0.974 / 10^18:", lhs, rhs)
assert lhs > rhs
m, k, g, H = 656, 1305, 125, 1370
assert Q(d, 2)*(1 + Q(d*d, 54100*(54100-2*d))) < k
assert k < 2*m < H and 1365-50 > k and 2*710-1365 >= 50
assert 710+m <= H and 2*(H-k) > g and 11*g > 2*m
assert 101+2+11 <= 120
for a in [A, C]:
    B, low = third/2-a, third-a
    middle = U//4+B/4
    center = max(middle, (x1+low)/2, low+H+m)
    assert center+H+m <= 31100 and center+710 <= x0
    assert x1-middle < 5050
    assert 2*middle-H > U//2+9
    assert 2*center+H < U//2+B-9
    assert 2*third+B/2-2*x1-3*H > 0
print("fixed interval at 0.974 verified")


# Section 10: first discard the large single-axis responses.
h = 10
d, x0, x1, A, C, Y0, Y1 = 2800, 32340, 33320, 5700, 13820, 23900, 30520
xh = 20
assert (C-A)%h == 0 and (x1-x0)%xh == 0
slope = {}
for i in range(A, C, h):
    for j in range(A, C, h):
        if j+h < 2*i and i+h < 2*j:
            slope[i+j] = slope.get(i+j, 0) + scale*h*h//(2*(i+h)*(j+h))


def margin(x):
    k0, k1 = U-x-xh, U-x
    lhs = 0
    for c0, mass in slope.items():
        if c0+x <= U//2:
            continue
        c1 = c0+2*h
        t0, t1 = k0-c1, k1-c0
        lo = max(6*Y0, 3*t1, 6*(k1-2*c0))
        hi = min(6*Y1, 4*t0, 6*k0-9*c1)
        score = (8*(hi-lo)*U*scale)//(6*(t1-d)**2)-F(t0)
        lhs += mass*max(score, 0)//scale
    rhs = sum(F(k0-y-1)//y+1 for y in range(Y0, Y1))
    return lhs-rhs


worst = min((margin(x), x) for x in range(x0, x1, xh))
print("minimum bridge margin at 0.972 / 10^18 and x:", worst)
assert worst[0] > 0
m, k, g, H = 705, 1406, 25, 1420
assert Q(d, 2)*(1 + Q(d*d, 52800*(52800-2*d))) < k
assert k < 2*m < H and 1419-10 > k and 2*715-1419 >= 10
assert 715+m <= H and 2*(H-k) > g and 57*g > 2*m
assert 770+2+57 <= 850
for a in [A, C]:
    B = third/2-a
    center = U//4+B/4
    assert center+H+m < x0 and center-H-m > 16500
    assert 2*center-x1 > 16500 and x1-center < 7700
    assert 2*center-H > U//2+3
    assert 2*center+H < U//2+B-3
    assert 2*third+B/2-2*x1 > 0
    assert 2*third+B/2-2*(center+715)-3*H > 0
print("fixed interval at 0.972 verified")


# Section 11: a second independent certificate using eight x intervals.
def coarse_margin(x, xh):
    k0, k1 = U-x-xh, U-x
    lhs = 0
    for c0 in range(2*A, 2*C-h, h):
        if c0+x <= U//2:
            continue
        c1 = c0+2*h
        i0 = max(A, c0+h-C, ((c0+h)//(3*h)+1)*h)
        n = max(0, c0+h-2*i0)//h
        mass = 2*scale*h*h*n*(3*c1*c1+h*h*(n*n-1))//(3*c1**4)
        t0, t1 = k0-c1, k1-c0
        lo = max(6*Y0, 3*t1, 6*(k1-2*c0))
        hi = min(6*Y1, 4*t0, 6*k0-9*c1)
        score = (8*(hi-lo)*U*scale)//(6*(t1-d)**2)-F(t0)
        lhs += mass*max(score, 0)//scale
    rhs = sum(h*F(k0-y-h)//y+1 for y in range(Y0, Y1, h))
    return lhs-rhs


bounds = [32340, 32380, 32430, 32500, 32600, 32730, 32890, 33080, 33320]
assert h == 10 and (Y1-Y0)%h == 0 and x0 == bounds[0] and x1 == bounds[-1]
small = [coarse_margin(x, y-x) for x, y in zip(bounds, bounds[1:])]
print("eight margins at 0.972 / 10^18:", small)
assert min(small) > 0
