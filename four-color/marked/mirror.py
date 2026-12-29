"""Shared matching readings and exact short records. Python 3.10+, stdlib.

The public entry points take a trivalent incidence list and a perfect matching.
There is no input coloring.  The dense transform here has 3**len(matching)
entries. Use it for small examples or as an independent point of comparison.
"""
from itertools import product
from collections import Counter
from foam import check
import ribbon

P = range(3)                       # exponents, in the order 1, omega, omega^2
UNIT = (1, 2, 3)                   # field elements, 0 denotes a blocked path


def times(x, y):
    return (x+y-2)%3+1 if x and y else 0


def exp(i):
    return i%3+1


def move(i, x):
    return 0 if x==0 else x^(i+1)


def trace(w, x):
    for i in w:
        x=move(i,x)
    return x


def action(w):
    w=tuple(w)
    return tuple(trace(w,x) for x in UNIT)


def join(a, b):
    return tuple(b[y-1] if y else 0 for y in a)


def diag(a):
    return tuple(i for i, y in enumerate(a) if i+1==y)


def accepts(a):
    return bool(diag(a))


def prefixes(w):
    states=[0]
    for i in w:states.append(states[-1]^(i+1))
    return states


def gate(x,y):
    return (y,x) if x!=y else ((x+1)%3,x,(x+2)%3)


# Same short representatives and same ordering as Mirror.rank in Lean.
WORDS = ((),(0,1,0)) + tuple((i,)*k for i in P for k in (2,1)) + tuple(
    gate(x,y) for x in P for y in P)
ACT = tuple(map(action,WORDS))
ID = {a:i for i,a in enumerate(ACT)}
JOIN = tuple(tuple(ID[join(a,b)] for b in ACT) for a in ACT)
ASK = tuple(tuple(accepts(ACT[k]) for k in row) for row in JOIN)


def record(w):
    k=0
    for i in w:k=JOIN[k][3+2*i]
    return k


def adaptive(ask):
    """Consult the yes/no oracle only. Each query starts again at the same cut."""
    def pair(i,known=True):
        x,y=(i+1)%3,(i+2)%3
        u,v=8+3*x+y,8+3*y+x
        a=ask(u)
        if not a and known:return u
        b=ask(v)
        if a and b:return 3+2*i
        return v if a else u if b else 1
    if ask(0):
        a,b=ask(8),ask(12)
        if not a and not b:return 16
        c=ask(16)
        if a and b and c:return 0
        if a and b:return 6
        if b and c:return 2
        if c and a:return 4
        return 8 if a else 12
    if ask(3):return pair(0)
    return pair(1) if ask(5) else pair(2,False)


def factor(k, n):
    v=0
    for i in diag(ACT[k]):v^=exp(n*i)
    return v


FACT = tuple(tuple(factor(k,n) for n in P) for k in range(17))


def arrange(stars, M):
    """List (incoming rim edge, matched edge) once per corner, in ring order."""
    stars,ends=ribbon.network(stars)
    M=tuple(M)
    parts=ribbon.circuits(stars,M)
    centers=set(M)
    remaining=set(range(len(stars)))
    rows=[]
    for ring in parts:
        row=[]
        for e,after in zip(ring,ring[1:]+ring[:1]):
            options=remaining.intersection(ends[e],ends[after])
            check(options,'break in rim')
            j=min(options)         # handles a two-edge cycle too
            remaining.remove(j)
            m,=centers.intersection(stars[j])
            row.append((e,m))
        rows.append(tuple(row))
    check(not remaining,'missing corner')
    rows=tuple(rows)
    check(Counter(map(frozenset,stars))==Counter(map(frozenset,web(rows))),'wrong reconstruction')
    return rows


def web(rows):
    return tuple((x,m,r[(i+1)%len(r)][0]) for r in rows for i,(x,m) in enumerate(r))


def inspect_rows(rows):
    rows=tuple(tuple(r) for r in rows)
    check(all(len(r)>=2 for r in rows),'need a nontrivial ring')
    s,edges=ribbon.network(web(rows))
    M=tuple(dict.fromkeys(m for r in rows for x,m in r))
    e=[x for r in rows for x,_ in r]
    check(len(set(e))==len(e) and set(e).isdisjoint(M),'rim edge reuse')
    return rows,M,len(edges)


def roots(rows, even_only=True):
    return tuple(row[0][0] for row in rows if not even_only or len(row)%2==0)


def standard(rows):
    return {x:1 for x in roots(rows)}


def seed(rows, base=None):
    v=standard(rows) if base is None else dict(base)
    check(set(v)<=set(roots(rows,False)) and
          all(type(i) is int and i in P for i in v.values()),'only representatives can be preset')
    return v


def conditional(rows, f, base):
    """Product of independent ring factors. A repeated m reads the same f[m]."""
    a=1
    for row in rows:
        k=record(f[m] for _,m in row)
        a=times(a, FACT[k][base.get(row[0][0],0)])
        if not a:break
    return a


def folded(a,n):
    """Apply the unnormalised three-point transform along n axes, in place."""
    check(len(a)==3**n,'length')
    step=1
    for _ in range(n):
        for start in range(0,len(a),3*step):
            for p in range(start,start+step):
                q,r=p+step,p+2*step
                x,y,z=a[p],a[q],a[r]
                a[p]=x^y^z
                a[q]=x^times(2,y)^times(3,z)
                a[r]=x^times(3,y)^times(2,z)
        step*=3
    return a


def table(rows, base=None):
    rows,M,n=inspect_rows(rows)
    base=seed(rows,base)
    a=bytearray(conditional(rows,dict(zip(M,y)),base) for y in product(P,repeat=len(M)))
    live=sum(bool(x) for x in a)
    folded(a,len(M))
    check(set(a)<={0,1},'expected a bit at every dot table')
    check(bool(live)==any(a),'lost all terms')
    return M,a,live


def solve(stars,M,base=None):
    rows=arrange(stars,M)
    rows,_,n=inspect_rows(rows)
    preset=seed(rows,base)
    m,readings,live=table(rows,preset)
    if not live:return None
    k=readings.index(1)
    d=[preset.get(e,0) for e in range(n)]
    for x in reversed(m):
        k,d[x]=divmod(k,3)
    return tuple(d)


def sample(n,skip=1):
    from examples import wheel_pair
    from probe import from_pairs
    return tuple(from_pairs(wheel_pair(n,skip))),tuple(range(n,2*n))


if __name__=='__main__':
    for n,k in ((3,1),(4,1),(5,1),(5,2),(10,2)):
        s,M=sample(n,k)
        rows=arrange(s,M)
        m,v,l=table(rows)
        print(n,k,'rings',list(map(len,rows)),'survivors',l,'lit',sum(v),'dots',solve(s,M))
