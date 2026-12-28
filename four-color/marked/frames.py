"""One physical web, eight unknown charts. A fixed questionnaire resilient
to any e wrong bits in total; an adaptive protocol without errors.
No graph coloring or word is supplied to the recovery routines.
"""
from __future__ import annotations
from dataclasses import dataclass
from functools import lru_cache
import argparse,json
from echo import POLE, tap, network, central, pullback, decode_batch
from span import PROBES, legal
from compass import alignments
from foam import check

QUARTER=(5,0,7,6,8,9,10,11,12,1,13,14,15,3,2,4,20,16,22,21,23,24,25,17,26,27,19,18,
         31,28,32,33,34,29,35,30)
MIRROR=(0,5,6,7,8,1,2,3,4,9,14,13,15,11,10,12,17,16,19,18,23,27,26,20,25,24,22,21,
        33,29,35,31,34,28,32,30)
DIRECTIONS=((0,1),(0,28),(2,19))
WITNESS=(2,22)
ANCHORS=(19,28,8,8,29,18,8,8)
ROOTS={
    1:((13,26),(15,34)),
    2:((14,25),(15,25)),
    3:((14,25),(15,25),(15,26)),
}
STRIPS={
    1:((18,0),(19,1),(1,1)),
    2:((29,1),(30,0),(35,0)),
    3:((29,1),(30,0),(31,0),(33,1),(35,0)),
}


@lru_cache(None)
def move(f):
    check(type(f) is int and f in range(8),"frame must be in 0..7")
    t=MIRROR if f&4 else tuple(range(36))
    if f&2:t=tuple(POLE[k] for k in t)
    if f&1:t=tuple(QUARTER[k] for k in t)
    return t


@dataclass(frozen=True)
class Response:
    frame:int
    at:tuple

    def bit(self,i,j):
        check(0<=i<len(self.at) and 0<=j<len(self.at),"bad address")
        return central()[self.at[i]][self.at[j]]

    def color(self,k=0):
        check(k in (0,1),"color family")
        t=move(self.frame)
        a,b,c=(t.index(i) for i in PROBES[k])
        return tuple((self.bit(i,a)^self.bit(i,b))+2*(self.bit(i,b)^self.bit(i,c))
                     for i in range(len(self.at)))


def model(f,w):
    w=tuple(w)
    check(all(type(x) in (bool,int) and x in (0,1) for x in w),"binary word")
    return Response(f,tuple(move(f)[v] for v in pullback(w)))


def landmark(net):
    """Reference-to-observed addresses. No hidden word or marks used.
    For one segment, the two choices refer to the same physical tables with
    parameters related by (frame XOR 4, complemented word).
    """
    m,r=divmod(len(net)-24,8)
    check(not r and m>=0,"size")
    choices=list(alignments(network(m),net))
    check(len(choices)==(16,2,1)[min(m,2)],"unsupported rotation system")
    return m,tuple(choices[0].edge[i] for i in range(36+12*m))


def channel(pos,rev):
    return tap(pos)+4*rev


def edge_pair(m,kind,i,j):
    # j=m+1 is a second copy of ground. Its chosen representative
    # deliberately changes the closing test.
    a=channel(i,0) if 1<=i<=m else 4
    b=channel(j,1) if 1<=j<=m else (8 if j==0 else 2 if kind==2 else 4)
    return a,b


def block(m,kind):
    check(m>=1 and kind in (1,2,3),"block")
    ans=list(ROOTS[kind])
    ans.extend((a,channel(i,r)) for i in range(1,m+1) for a,r in STRIPS[kind])
    if kind>=2:
        ans.extend(edge_pair(m,kind,i,i+1) for i in range(m+1))
    if kind==3:
        h=(m+2)//2
        ans.extend(edge_pair(m,kind,i,i+h) for i in range(h))
    return ans


def fee(m,e):
    check(m>=1 and e>=0,"positive m and nonnegative error budget")
    return 3*m+2 if e==0 else (3*e+2)*m+2*e+1+(m+1)*e+(m+2)//2


def layout(m,e):
    kinds=[1] if not e else [2]*(e-1)+[3]
    parts=[(j,block(m,j)) for j in kinds]
    check(sum(len(q) for j,q in parts)==fee(m,e),"length")
    return parts


def fixed(m,e):
    return [q for j,qs in layout(m,e) for q in qs]


def dots(table,pairs):
    return tuple(table.bit(a,b) for a,b in pairs)


def adaptive(m,bit):
    """No lies. First learn the chart, then interrogate only one column."""
    check(m>=0,"negative length")
    receipt=[]
    def ask(a,b):
        v=bit(a,b)
        check(type(v) is int and v in (0,1),"not a bit")
        receipt.append((a,b,v))
        return v
    reply=tuple(ask(a,b) for a,b in DIRECTIONS)
    f,=[f for f in range(8) if dots(model(f,()),DIRECTIONS)==reply]
    w=tuple(ask(ANCHORS[f],tap(i)) for i in range(1,m+1))
    return (f,w),receipt


def decode(m,e,data):
    """Try at most eight charts. No search over 2**m possible words.
    Decode the pointwise or cyclic part, then verify *all* physical answers.
    Outside the indicated error radius inconsistent receipts can be rejected
    but an incorrect nearest word cannot always be detected.
    """
    data=tuple(data)
    check(len(data)==fee(m,e) and all(type(v) is int and v in (0,1) for v in data),"invalid batch")
    parts=layout(m,e)
    qs=[q for _,part in parts for q in part]
    found=[]
    for f in range(8):
        if e and (f&2):
            base=model(f,(0,)*m)
            corrected=[]
            start=0
            for k,part in parts:
                end=start+len(part)
                pos=start+len(ROOTS[k])+len(STRIPS[k])*m
                corrected.extend(data[i]^base.bit(*qs[i]) for i in range(pos,end))
                start=end
            try:
                w=decode_batch("P",m,e,corrected)
            except ValueError:
                continue
        else:
            votes=[[0,0] for _ in range(m)]
            start=0
            for k,part in parts:
                size=len(STRIPS[k])
                # Read the expected strip for each of the two letter values.
                single=block(1,k)[len(ROOTS[k]):len(ROOTS[k])+size]
                x,y=(dots(model(f,(b,)),single) for b in (0,1))
                for i in range(m):
                    p=start+len(ROOTS[k])+i*size
                    for b,expect in enumerate((x,y)):
                        votes[i][b]+=sum(a!=v for a,v in zip(expect,data[p:p+size]))
                start+=len(part)
            if any(a==b for a,b in votes):
                continue
            w=tuple(int(a>b) for a,b in votes)
        expected=dots(model(f,w),qs)
        if sum(a!=v for a,v in zip(expected,data))<=e:
            found.append((f,w))
    check(len(found)==1,"inconsistent readings")
    return found[0]


def recover(net,bit,goal="table",errors=0,flex=True):
    """Requires the specified family of oriented films. A different embedding
    or arbitrary films do not inherit these guarantees. Return actual edges.
    """
    check(goal in ("mark","table","color") and type(errors) is int and errors>=0,"task")
    m,addr=landmark(net)
    if goal=="mark":
        return tuple(addr[i] for i in WITNESS),[]
    receipts=[]
    def local(a,b):
        v=bit(addr[a],addr[b])
        receipts.append((addr[a],addr[b],v))
        return v
    if flex:
        check(errors==0,"adaptive optimality here is for truthful replies")
        (f,w),_=adaptive(m,local)
    else:
        if not m:
            check(not errors,"bare core fault tolerance is not covered")
            (f,w),_=adaptive(0,local)
        else:
            f,w=decode(m,errors,[local(*q) for q in fixed(m,errors)])
    R=model(f,w)
    if goal=="color":
        palette=dict(zip(addr,R.color()))
        check(legal(net,palette),"wrong painting")
        return palette,receipts
    inv={e:i for i,e in enumerate(addr)}
    return (lambda a,b:R.bit(inv[a],inv[b])),receipts


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("word",nargs="?",default="001101")
    p.add_argument("--frame",type=int,default=6)
    p.add_argument("--errors",type=int,default=1)
    p.add_argument("--flip",type=int,nargs="*",default=[],help="flip replies, one-based, fixed protocol")
    args=p.parse_args()
    check(set(args.word)<={"0","1"} and args.word,"nonempty word")
    w=tuple(map(int,args.word))
    m=len(w)
    e=args.errors
    S=model(args.frame,w)
    faults=set(args.flip)
    check(len(faults)<=e and all(1<=i<=fee(m,e) for i in faults),"error guarantee")
    data=[S.bit(*q)^int(i in faults) for i,q in enumerate(fixed(m,e),1)]
    f,v=decode(m,e,data)
    quick,path=adaptive(m,S.bit)
    check((f,v)==quick==(args.frame,w) and S.bit(*WITNESS)==1,"different state")
    print(json.dumps(dict(frame=f,word="".join(map(str,v)),mark=WITNESS,zero_error_steps=path,
                          fixed=len(data),flipped=sorted(faults),validated=legal(network(m),S.color()))))
