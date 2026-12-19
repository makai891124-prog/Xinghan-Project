"""Exact rational checks of the risk ratio, using only the standard library."""
from fractions import Fraction as F

def run(X):
    h = [F(i%2) for i in range(X+1)]
    V, primes = F(1), []
    for q in range(3,X+1,2):
        if any(q % p == 0 for p in primes if p*p<=q): continue
        primes.append(q)
        V *= F(q-2, q-1)
        for i in range(q,X+1,2*q):
            h[i] = 0 if i % (q*q) == 0 else h[i]*F(1,q-2)
    G = sum(h)
    R = V*G
    print('X',X,'R2',format(float(R),'.9f'))
    for q in primes:
        for i in range(q,X+1,2*q):
            G -= h[i]
            h[i] = F(0)
        V *= F(q-1,q-2)
        prev, R = R, V*G
        assert 0<= R-prev <= F(1,q-1)
        for t in (6,7,8,9):
            if prev < F(t,10) <= R:
                print(t/10,q,format(float(prev),'.9f'),format(float(R),'.9f'))
    assert R==V==G==1

if __name__ == '__main__':
    for x in (100,1000,5000,20000):
        run(x)
