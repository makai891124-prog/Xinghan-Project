"""One spherical chain, two choices of the core. Construct and read the chart.

Interface order (8,4,0) instead of the order used in span.py. The upper and
lower films on the core move together. No compatible coloring is an input.
"""
from __future__ import annotations
import argparse
from dataclasses import dataclass
import json
from functools import lru_cache
from foam import check, faces
from span import base, reader, unit, FRESH, PROBES, legal

POLE=(28,31,22,24,32,29,21,18,30,33,19,27,35,26,25,34,16,20,7,10,17,6,2,23,3,14,13,11,
      0,5,8,1,4,9,15,12)
REF=(8,4,0)
MODES=("U","P")
COMMON=(2,22)


def network(n):
    check(type(n) is int and n>=0,"segment count")
    x,h=base(40).net,base(2).net
    out=list(x[1:] if n else x)
    cut=REF
    for i in range(n):
        m=dict(zip((2,5,0),cut))
        m.update({e:36+12*i+j for j,e in enumerate(FRESH)})
        for j in (1,2,3,4,5,7,8,9):
            out.append(tuple(m[e] for e in h[j]))
        cut=tuple(m[e] for e in (4,6,9))
        if i+1==n:
            out.append(tuple(m[e] for e in h[6]))
    g=tuple(out)
    check(len(g)==24+8*n and len(faces(g))==14+4*n,"rotation")
    return g


@lru_cache(None)
def central():
    r=reader(())
    return tuple(r.row(e) for e in range(36))


def orientation(mode):
    check(mode in MODES,"unknown core")
    return POLE if mode=="P" else tuple(range(36))


def pullback(w):
    return tuple(range(36))+tuple(REF[v-1] for b in w for v in unit(b))


@dataclass(frozen=True)
class Record:
    mode: str
    at: tuple
    M: tuple

    def bit(self,e,f):
        check(0<=e<len(self.at) and 0<=f<len(self.at),"bad edge")
        return self.M[self.at[e]][self.at[f]]

    def color(self,k):
        p=orientation(self.mode)
        cols=tuple(p[j] for j in PROBES[k])
        def read(e):
            x,y,z=(self.bit(e,t) for t in cols)
            return (x^y)+2*(y^z)
        return tuple(map(read,range(len(self.at))))


def make(mode,w):
    check(all(type(i) in (bool,int) and i in (0,1) for i in w),"binary word")
    spin=orientation(mode)
    return Record(mode,tuple(spin[k] for k in pullback(w)),central())


def tap(i):
    """Letter indices start at 1. The ground is handled by pin()."""
    return 40+12*(i-1)


def pin(m,i):
    return tap(i) if 1<=i<=m else 4


def physical(mode,m,i,j):
    """Return two actual edge identifiers and the known sign of the question.
    The bit at position 0 (or the optional padding m+1) is fixed to zero.
    """
    check(mode in MODES and 0<=i<=m+1 and 0<=j<=m+1,"unknown location")
    if mode=="P":
        return pin(m,i),pin(m,j),1
    check(i==0 and 1<=j<=m,"U permits single-coordinate queries here")
    return 19,tap(j),0


def bound(mode,m,e,adaptive):
    check(mode in MODES and m>=0 and e>=0,"bad budget")
    if not m or not e:
        return m
    if mode=="U":
        return m*(e+1)+e if adaptive else m*(2*e+1)
    if not adaptive:
        return (m+1)*e+(m+2)//2
    check(e==1,"adaptive P formula here is only for one lie")
    d=0
    while m+d+1>1<<d:
        d+=1
    return m+d


def schedule(mode,m,e):
    if mode=="U" or not e:
        return [(0,j) for j in range(1,m+1) for _ in range(2*e+1)]
    if not m:
        return []
    h=(m+2)//2
    tour=[(i,i+1) for i in range(m+1)]
    return tour*e+[(i,i+h) for i in range(h)]


def read_one(m,ask):
    """One lie in total. The first m replies give a tentative prefix walk.
    A preceding error flips a suffix beginning at p+1. All indices below
    are counts of correct prefix letters, 0<=p<m. Probe k tests p<k.
    """
    z=[0]
    for i in range(m):
        z.append(z[-1]^ask(i,i+1))
    def corrected(p):
        return tuple(z[i] ^ int(i>p) for i in range(1,m+1))
    a,d=0,bound("P",m,1,True)-m
    while a<m:
        check(d>0 and m-a+d+1<=1<<d,"insufficient slack")
        d-=1
        k=min(m,a+(1<<d)-1)
        if ask(0,k)==z[k]:
            a=k
            continue
        # Now all surviving hypotheses used their one lie. Index k denotes
        # the tentative word itself. Never discard it on the first mismatch.
        lo,hi=a,k+1
        while lo+1<hi:
            mid=(lo+hi)//2
            if ask(0,mid)==z[mid]:
                lo=mid
            else:
                hi=mid
        return corrected(m if lo==k else lo)
    return corrected(m)


def read_each(m,e,ask):
    out=[]
    for i in range(1,m+1):
        votes=[0,0]
        while max(votes)<=e:
            votes[ask(0,i)]+=1
        answer=int(votes[1]>votes[0])
        out.append(answer)
        e-=votes[1-answer]
    return tuple(out)


def known(w,i):
    return w[i-1] if 1<=i<=len(w) else 0


def interchange(mode,m,e,bit,adaptive=True):
    """Call bit(edge,edge) without seeing the hidden word. Keep the transcript."""
    cap=bound(mode,m,e,adaptive)
    receipt=[]
    def query(i,j):
        a,b,s=physical(mode,m,i,j)
        check(len(receipt)<cap,"budget exceeded")
        v=bit(a,b)
        check(v in (0,1),"not a bit")
        receipt.append((i,j,a,b,s,v))
        return v^s
    if adaptive:
        if mode=="P" and e==1:
            guess=read_one(m,query)
        else:
            guess=read_each(m,e,query)
    else:
        plan=schedule(mode,m,e)
        data=[query(i,j) for i,j in plan]
        guess=decode_batch(mode,m,e,data)
    return guess,receipt


def decode_batch(mode,m,e,data):
    """Recover the transmitted word in polynomial time. For P, e copies of
    each cycle bit have at most one wrong majority, or at most two ties
    and no wrong strict majority. Check the resulting short list against
    all the replies including chords. The promise is at most e bit flips.
    """
    plan=schedule(mode,m,e)
    check(len(plan)==len(data) and all(v in (0,1) for v in data),"batch")
    if not e or not m:
        return tuple(data)
    if mode=="U":
        k=2*e+1
        return tuple(int(sum(data[i:i+k])>e) for i in range(0,len(data),k))
    size=m+1
    ones=[sum(data[i:e*size:size]) for i in range(size)]
    majority=[int(2*x>e) for x in ones]
    ties=tuple(i for i,x in enumerate(ones) if 2*x==e)
    variants=[()]+[(i,) for i in range(size)]
    if len(ties)==2:
        variants.append(ties)
    support=[]
    for where in variants:
        walk=majority.copy()
        for i in where:
            walk[i]^=1
        if sum(walk)%2:
            continue
        z=[0]
        for x in walk[:-1]:
            z.append(z[-1]^x)
        w=tuple(z[1:])
        if sum(v!=(known(w,i)^known(w,j)) for (i,j),v in zip(plan,data))<=e:
            support.append(w)
    check(len(support)==1,"inconsistent batch")
    return support[0]


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("word",nargs="?",default="001101")
    p.add_argument("--flip",type=int,default=3,help="reverse reply number i, counting from 1 (0 for none)")
    args=p.parse_args()
    check(set(args.word)<={"0","1"} and args.flip>=0,"bad trial")
    w=tuple(map(int,args.word))
    m=len(w)
    net=network(m)
    for b in MODES:
        r=make(b,w)
        check(r.bit(*COMMON) and all(legal(net,r.color(k)) for k in (0,1)),"witness")
        for flag in (True,False):
            def reply(a,c,ix=iter(range(1,10**9))):
                return r.bit(a,c)^int(next(ix)==args.flip)
            answer,log=interchange(b,m,1,reply,flag)
            check(answer==w,"did not recover")
            print(json.dumps(dict(mode=b,adaptive=flag,answer=answer,used=len(log),
                  cap=bound(b,m,1,flag),flipped=args.flip if args.flip<=len(log) else 0,
                  columns=["i","j","edge1","edge2","sign","received"],steps=log)))
