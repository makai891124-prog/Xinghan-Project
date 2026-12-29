"""Partial translations of the three incoming values on the prism.

A column (d,r) has d dots on the two rails together, r on its outgoing
rung. Indices start at 0. No state here is a Tait coloring. A wrong
degree has zero *target coefficient*, not a measured foam value.
"""
from __future__ import annotations
from collections import Counter,defaultdict,deque
from wheel import check,columns

ABC=tuple((i%3,i//3)for i in range(9))
A,B,C,D,E,F,G,H,X=ABC
LEVEL=range(3)
SHORT=("I","AA","AD","DA","A","BD","AC","B","AE","D","AG","","C","E","G","F")
PINS=(("BD","BC","BF"),("AD","AC","AF"),("AA","DA","AE"))


def parse(s):
    check(type(s)is str and set(s)<=set("ABCDEFGHI"),"letter A through I")
    return tuple(ABC[ord(x)-65]for x in s)


def validate(w):
    check(all(type(d)is int and d>=0 and type(r)is int and r>=0
              for d,r in w),"nonnegative integer columns")


def cuts(w):
    """An entry is a mask of original inputs, pulled back from one column."""
    validate(w)
    height=0
    for d,r in w:
        height+=d+r-1
        yield height,sum(1<<i for i in LEVEL
                         if r<=2 and 0<=i+height<=2 and i+height+r!=2)


def pack(k,m):
    if not m:
        return 0
    check(1<=m<=7 and all(0<=i+k<=2 for i in LEVEL if m>>i&1),"invalid domain")
    if k==-2:
        return 1
    if k==-1:
        return 1+m//2
    if k==0:
        return 4+m
    return 11+m if k==1 else 15


def decode(c):
    check(type(c)is int and 0<=c<16,"four bits")
    if c<=1:
        return (0,0)if not c else (-2,4)
    if c<=4:
        return -1,2*(c-1)
    if c<=11:
        return 0,c-4
    return (1,c-11)if c<15 else (2,1)


def key(w):
    k,m=0,7
    for k,b in cuts(w):
        m&=b
    return pack(k,m)


def after(a,b):
    """Apply a and then b, including checks at their common boundary."""
    k,m=decode(a)
    l,n=decode(b)
    return pack(k+l,m & (n>>k if k>=0 else n<<-k))


def matrix(c):
    k,m=decode(c)
    return sum(1<<(3*i+i+k)for i in LEVEL if m>>i&1)


def fixed(c):
    k,m=decode(c)
    return m.bit_count()if not k else 0


def single(w):
    return int(fixed(key(w))==1)


def pin(i,j):
    check(i in LEVEL and j in LEVEL,"entry")
    return parse(PINS[i][j])


def difference(u,v):
    """A suffix testing one matrix cell, not necessarily equal dot budgets."""
    delta=matrix(key(u))^matrix(key(v))
    if not delta:
        return None
    i,j=divmod((delta&-delta).bit_length()-1,3)
    return pin(j,i)


def quota(p):
    """Redistribute only inside each column. No repeated address is needed."""
    check(len(p)>=3 and all(type(v)is int and v>=0 for v in p),"quotas")
    h=lo=hi=0
    for v in p:
        h+=v-1
        lo=min(lo,h)
        hi=max(hi,h)
    if h or hi-lo>2:
        return None
    if not hi-lo:
        return (B,)*(len(p)-1)+(D,)
    start=-lo
    w=[]
    for v in p:
        w.append((A,D if start==2 else B,C if start==0 else E,F)[v])
        start+=v-1
    return tuple(w)


def order(w):
    """Move whole columns without reallocating dots inside any column."""
    check(len(w)>=3,"prism size")
    validate(w)
    if sum(d+r for d,r in w)!=len(w)or any(q not in ABC[:8]for q in w):
        return None
    counts=Counter(w)
    _,b,c,d,e,f,g,h=(counts[q]for q in ABC[:8])
    tails="B"*b+"CA"*c+"D"*d+"FAA"*f+"GA"*g+"HAA"*h
    if c+f+h:
        unit="CA"if c else "FAA"if f else "HAA"
        return parse(unit[:-1]+"EA"*e+"A"+tails.replace(unit,"",1))
    if e:
        return parse("E"+"D"*d+"A"+"EA"*(e-1)+"B"*b+"GA"*g)
    if g and b:
        return parse("GBA"+"B"*(b-1)+"D"*d+"GA"*(g-1))
    if g and d:
        return parse("DGA"+"D"*(d-1)+"GA"*(g-1))
    if g:
        return parse("GGAA"+"GA"*(g-2))
    return parse("B"*b+"D"*d)if b and d else None


def both(p):
    """Assign within columns, then permute them. Return both steps."""
    check(len(p)>=3 and all(type(v)is int and v>=0 for v in p),"quota")
    if sum(p)!=len(p)or max(p)>3:
        return None
    if max(p)==1:
        w=quota(p)
        return w,w
    first=tuple((A,B,C,F)[v]for v in p)
    return first,order(first)


def addresses(w):
    """Return physical edge names. Split two rail dots across both rails."""
    validate(w)
    out=[]
    for (d,r),(x,y,z) in zip(w,columns(len(w))):
        if d:
            out.extend([x]+[y]*(d-1))
        out.extend([z]*r)
    return tuple(out)


def reorder_physical(triples):
    """Preserve actual top/bottom/rung triples, including repeated edges."""
    stock=defaultdict(deque)
    w=[]
    for x,y,z in triples:
        check(all(type(v)is int and v>=0 for v in (x,y,z)),"triple")
        w.append((x+y,z))
        stock[w[-1]].append((x,y,z))
    new=order(w)
    if new is None:
        return None
    return tuple(stock[v].popleft()for v in new)


def choices(options):
    """Count successes with arbitrary local restrictions. Options per site
    are *distinct* candidates (d,r) with positive integer multiplicities.
    A wrong total degree or an impossible local choice contributes zero.
    """
    check(len(options)>=3,"prism size")
    weights={11:1}
    for site in options:
        nxt=Counter()
        for item,n in site.items():
            check(type(n)is int and n>0,"multiplicity")
            t=key((item,))
            for a,b in weights.items():
                if c:=after(a,t):
                    nxt[c]+=n*b
        weights=nxt
    return sum(v for c,v in weights.items()if fixed(c)==1)


def count_quota(p):
    check(len(p)>=3 and all(type(v)is int and v>=0 for v in p),"quota")
    return choices([{(d,r):d+1 for d,r in ABC[:8]if d+r==v} for v in p])


if __name__=="__main__":
    for a in ("ACD","ADC","BBB","DDD","CACACA","AAAGGAGGB"):
        w=parse(a)
        print(a,"masks",list(cuts(w)),"key",key(w),"one",single(w))
        p=[d+r for d,r in w]
        for task,t in (("inside",quota(p)),("columns",order(w))):
            print(" ",task,addresses(t)if t else None)
