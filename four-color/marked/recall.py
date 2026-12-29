"""Minimal history labels for the latitude experiment. Stdlib, oldest step first.

Integers count states. The schedule and the types of observable are public.
No decoding operation promises to recover a discarded order.
"""
from math import prod

from latitude import inputs
from foam import check


def bits(history):
    out = tuple(history)
    check(all(type(d) is int and d in (0,1) for d in out),'use 0 or 1')
    return out


def frame(n,w):
    inputs(n,1)
    w = bits(w)
    m = sum(w)
    return m%n,(2*m-len(w))%4


def compose(n,s,t):
    return (s[0]+t[0])%n,(s[1]+t[1])%4


def goal(n,s):
    i = -s[0]%n
    return i,(i+s[1])%4


def address(n,s):
    i,j = goal(n,s)
    return i*4+(i+j)%4


def sample(n,code):
    inputs(n,1)
    check(type(code) is int and 0<=code<4*n,'address')
    i,r = divmod(code,4)
    a = -i%n
    return (1,)*a+(0,)*((a+2*i-r)%4)


def probe(i):
    """Next command after asking at i."""
    return int(i%4==3)


def identify(n,ask,move):
    """ask() sees only Home. move(d) advances the same machine, never resets."""
    inputs(n,1)
    for i in range(4*n-1):
        if ask():
            return i
        if i<4*n-2:
            move(probe(i))
    return 4*n-1


def distinguish(n,s,t):
    """Given two known candidates, produce a single distinguishing continuation."""
    if s==t:
        return None
    i,j = min((goal(n,c) for c in (s,t)),key=sum)
    return (1,)*i+(0,)*j


def fixed(n,k,m):
    """Rebuild the two registers from the known time and one residue."""
    return m%n,(2*m-k)%4


def room(n,k,remaining):
    """Visible residues and exact number of classes on one fixed map."""
    inputs(n,1)
    check(all(type(t) is int and t>=0 for t in (k,remaining)),'invalid dimensions')
    bound = min(k+1,2*n)
    live = tuple(m for m in range(bound) if sum(goal(n,fixed(n,k,m)))<=remaining)
    return live,min(bound,len(live)+1)


def bases(n,gaps):
    inputs(n,1)
    check(all(type(k) is int and k>=0 for k in gaps),'invalid schedule')
    return tuple(min(2*n,1+k) for k in gaps)


def count(n,gaps):
    return prod(bases(n,tuple(gaps)))


def pack(n,gaps,w):
    """Gaps go from oldest to newest. Each boundary is a permitted restore."""
    gaps,w = tuple(gaps),bits(w)
    radices = bases(n,gaps)
    check(len(w)==sum(gaps),'wrong length')
    code = i = 0
    for d,r in zip(gaps,radices):
        code = code*r+sum(w[i:i+d])%(2*n)
        i += d
    return code


def split(n,gaps,code):
    """Read only the required per-block counts."""
    radices = bases(n,gaps)
    check(type(code) is int and 0<=code<prod(radices),'invalid archive')
    a = []
    for b in reversed(radices):
        code,m = divmod(code,b)
        a.append(m)
    return tuple(reversed(a))


def representative(n,gaps,code):
    gaps = tuple(gaps)
    counts = split(n,gaps,code)
    return tuple(d for k,m in zip(gaps,counts) for d in (1,)*m+(0,)*(k-m))


def restore(n,gaps,code):
    """Return all boundary clocks from the label. This also streams one block at a time."""
    gaps = tuple(gaps)
    s = (0,0)
    for k,m in zip(gaps,split(n,gaps,code)):
        s = compose(n,s,fixed(n,k,m))
        yield s


def blind(n,k,r):
    check(type(r) is int and type(k) is int and 0<=r<=k,'blind depth')
    return count(n,(k-r,)+(1,)*r)


def withdraw(n,m,slants):
    """Given removed slants (or their residue), subtract from the known-time register."""
    return (m-slants)%(2*n)


if __name__=='__main__':
    print('5 columns, 20 commands')
    print('unknown duration',4*5,'worst readings',4*5-1)
    for i in (0,1,5,10,20):
        print('blind depth',i,'states',blind(5,20,i))
    print('save every 5',count(5,[5]*4))
