"""A single punctured cube, two observation tasks. All arithmetic here is exact.

Interior dots are indexed by 3..11. A 0,1,2 counts dots modulo three.
In the field, 0 is zero and 1,2,3 encode 1,omega,omega^2 respectively.
"""
from __future__ import annotations
from functools import reduce
from operator import xor

WEB=((0,3,5),(3,4,6),(4,1,7),(2,8,11),(5,8,9),(6,9,10),(7,10,11))
PORTS=(0,1,2)
SHORT=(None,3,4,8)
SIX=tuple(((-r-u)%3,u,0) for r in range(3) for u in range(2))


def extension(i,j,k):
    return tuple(t%3 for t in (i,j,-i,-i-j,2-j,k,i-k,j+k,1-k))


ROOTS=tuple(extension(*x) for x in ((1,0,0),(2,0,0),(1,2,0),(1,0,1)))


def digits(xs,n):
    ys=tuple(xs)
    if len(ys)!=n or any(type(x) is not int or not 0<=x<=2 for x in ys):
        raise ValueError(f'expected {n} ternary digits')
    return ys


def save(d):
    d=digits(d,9)
    return (sum(d)%3,*(sum(x*y for x,y in zip(d,c))%3 for c in ROOTS))


def fill(x):
    r,h,a,b,c=digits(x,5)
    gap=a-h
    y,v,t=h+a,gap-b,c-h
    s=r-y-v-t
    return tuple(i%3 for i in (-s-gap,v,gap-s,0,y,t,0,0,0))


def merge(x,y):
    return tuple((a+b)%3 for a,b in zip(digits(x,5),digits(y,5)))


def rank(x):
    return sum(t*3**i for i,t in enumerate(digits(x,5)))


def back(n):
    if type(n) is not int or not 0<=n<243:raise ValueError('id outside 0..242')
    return tuple(n//(3**i)%3 for i in range(5))


def sound(x):
    return reduce(xor,(i+1 for i in x[1:]),0)


def sealed(x):
    """0 means always dark. Otherwise name 1+r+3*j."""
    q=sound(digits(x,5))
    return 1+x[0]+3*(q-1) if q else 0


def six(m):
    if type(m) is not int or not 0<=m<10:raise ValueError('id outside 0..9')
    return tuple(int(bool(m) and (m-1)%3==r and ((m-1)//3+u)%3!=0)
                 for r in range(3) for u in range(2))


def tick(e):
    if e is not None and (type(e) is not int or e not in range(3,12)):
        raise ValueError('interior edge outside 3..11')
    return tuple(int(i==e) for i in range(3,12))


STEPS=tuple(save(tick(i)) for i in SHORT)
ANSWERS={six(i):i for i in range(10)}


def panel(x):
    return tuple(sealed(merge(x,t)) for t in STEPS)


def record(x):
    return tuple(q for m in panel(x) for q in six(m))


def times(i,t):
    """Multiply t by omega^i."""
    return 1+(t-1+i)%3 if t else 0


def recover(bits):
    """Reject inconsistent recordings, including cross-chart inconsistencies."""
    a=tuple(bits)
    if len(a)!=24 or any(type(i) is not int or i not in (0,1) for i in a):
        raise ValueError('expected 24 bits')
    m=[ANSWERS.get(a[i:i+6]) for i in range(0,24,6)]
    if None in m or not (m[0] or m[1]):raise ValueError('inconsistent readings')
    r=(m[0]-1)%3 if m[0] else (m[1]-2)%3
    u,v,w,z=(1+(i-1)//3 if i else 0 for i in m)
    h1=v^times(1,u)
    h2=times(2,w^u)
    h3=times(1,z^u)
    h0=u^h1^h2^h3
    if not all((h0,h1,h2,h3)):raise ValueError('impossible zero factor')
    ans=r,h0-1,h1-1,h2-1,h3-1
    if record(ans)!=a:raise ValueError('inconsistent readings')
    return ans


def witness(x,y):
    """One physical experiment that distinguishes x,y, or None if no such test exists."""
    for i,(a,b) in enumerate(zip(record(x),record(y))):
        if a!=b:return (SHORT[i//6],SIX[i%6],a,b)
    return None


if __name__=='__main__':
    for i in (0,1,2,3,4,5,6,7,8,9,242):
        x=back(i)
        print(i,fill(x),panel(x),''.join(map(str,record(x))),recover(record(x)))
