"""Exact low-degree observation of two-ended webs, with no input coloring.

Use the translation coordinates s=E1, d=E2+s^2, p=E3+s E2.
Integer bits in increasing order are coefficients in BASIS. In particular
a nonzero *four- or five-dot polynomial* here has zero origin scalar.
"""
from __future__ import annotations
import argparse,json
from functools import lru_cache,reduce
from itertools import combinations
from operator import xor

from reach import pin,physical,tail,tap
from span import unit
from moments import SQUARE,TIMES,toggle,times_linear
from foam import check

BASIS={0:(),1:(),2:("1",),3:("s",),4:("s^2","d"),5:("s^3","s d","p")}


def written(n,value):
    check(0<=value<1<<len(BASIS[n]),"invalid coefficients")
    return " + ".join(u for i,u in enumerate(BASIS[n]) if value>>i&1) or "0"


def mul(z,w):
    a,b=z
    c,d=w
    return TIMES[a][c],TIMES[a][d]^TIMES[b][c]


def jet(x):
    return x,SQUARE[x]


def trace(x):
    return x^SQUARE[x]


@lru_cache(8192)
def point(k,ids):
    return pin(k).moment(*ids)


def lab(k,bits):
    """Only the caller building the oracle knows the choice of movies."""
    w=tuple(bits)
    check(k in ("C","S","D") and all(x in (0,1) for x in w),"outside family")
    base=36+12*len(w)
    rename={u:e for e,u in tail(len(w)).items() if u>=base}

    def product_at(edges):
        l,r=[],[]
        h=1,0
        for e in edges:
            if e<36:
                l.append(e)
            elif e<base:
                i,j=divmod(e-36,12)
                h=mul(h,jet(unit(w[i])[j]))
            else:
                r.append(rename[e])
        if not l or not r:
            return 0,0
        a,b=point("Y",tuple(sorted(r)))
        # Conjugate coefficients. Never square the nilpotent parameter.
        return mul(mul(point(k,tuple(sorted(l))),(SQUARE[a],SQUARE[b])),h)

    def centered(m):
        if len(m)==2:
            return trace(product_at(m)[0])
        if len(m)==4:
            return trace(product_at(m)[1])
        if len(m)==5:
            return trace(product_at(m)[0])
        raise ValueError("unsupported centered degree")

    def ask(edges):
        m=tuple(edges)
        check(len(m) in BASIS and all(type(e) is int and 0<=e<base+36 for e in m),"bad probe")
        # Select occurrences, not distinct edge names.
        return sum(reduce(xor,(centered(a) for a in combinations(m,j)),0)<<i
                   for i,j in enumerate((2,4,5)) if len(m)>=j)
    return ask


def reduce_first(p,a):
    """Substitute a in the lowest base-four exponent digit."""
    powers=(1,a,SQUARE[a],int(a!=0))
    out={}
    for k,v in p.items():
        toggle(out,k>>2,TIMES[v][powers[k&3]])
    return out


def pick(k,edge):
    """Extract a nonzero term by conditional field sums, including on D."""
    x=pin(k)
    n=len(x.axes)-2
    p=times_linear(x.W,x.mask[edge],1)
    a=[1,2]
    for j in range(n,0,-1):
        need=p.get(4**j-1,0)
        check(need,"zero moment")
        options=[reduce_first(p,q) for q in range(4)]
        result=[o.get(4**(j-1)-1,0) for o in options]
        check(reduce(xor,result)==need,"conditional sum")
        c=next(i for i,x in enumerate(result) if x)
        a.append(c)
        p=options[c]
    def read(m):
        return reduce(xor,(c for i,c in enumerate(a)if m>>i&1),0)
    check(p.get(0,0) and all(map(read,x.factors)),"no nonzero term")
    return tuple(map(read,x.mask))


def color(k,w):
    """One labeling compatible with this recovered history, in physical order."""
    a=pick(k,18)
    r=tuple(SQUARE[t] for t in pick("Y",22))
    b=tail(len(w))
    labels=a+tuple(t for x in w for t in unit(x))+tuple(r[i] for i in range(39) if i not in (4,0,8))
    check(all(labels[v]==r[i] for i,v in b.items()),"right seam")
    check(all({labels[e] for e in u}=={1,2,3} for u in physical(len(w))),"vertex conflict")
    return labels


def plan(m,limit):
    check(type(m) is int and m>=0 and limit in (4,5),"bad request")
    y=tail(m)[22]
    if limit==4 or not m:
        return [(18,y,4,4)]+[(19,y,tap(i),tap(i)) for i in range(1,m+1)]
    return [(18,y,tap(i),0,0) for i in range(1,m+1)]


def solve(m,limit,ask):
    """The decoder sees the number of blocks, a dot limit and an oracle only.
    Successful decoding assumes truthful replies from the advertised family.
    At limit 4 the question is restricted to C/S if there is a middle block.
    """
    requests=plan(m,limit)
    answers=[ask(q) for q in requests]
    if limit==4 or not m:
        check(answers[0] in (0,1,3),"bad first answer")
        k={0:"D",1:"C",3:"S"}[answers[0]]
        if k=="D" and m:
            raise ValueError("every word is indistinguishable through four dots on D")
        check(all(x in (1,3)for x in answers[1:]),"bad switch answer")
        w=tuple(int(x==1) for x in answers[1:])
    else:
        head={0:"D",3:"C",1:"S"}
        check(all((x&3) in head and 0<=x<8 for x in answers),"bad coefficients")
        k=head[answers[0]&3]
        check(all(head[x&3]==k for x in answers),"inconsistent histories")
        w=tuple((x>>2)^int(k!="D") for x in answers)
    log=[dict(dots=q,coefficients=v,polynomial=written(len(q),v)) for q,v in zip(requests,answers)]
    return dict(left=k,word="".join(map(str,w)),questions=log,color=color(k,w))


if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("--left",choices=("D","C","S"),default="S")
    a.add_argument("--word",default="010")
    a.add_argument("--limit",type=int,choices=(4,5),default=5)
    args=a.parse_args()
    if set(args.word)-{"0","1"}:
        a.error("word must be binary")
    try:
        print(json.dumps(solve(len(args.word),args.limit,lab(args.left,tuple(map(int,args.word))))))
    except ValueError as exc:
        a.error(str(exc))
