"""Questions on a common face. Positions of the switches start at 1.
The hidden word, a coloring and a list of possible words are never
arguments of a decoder. Errors are adversarial across the whole run.
"""
from __future__ import annotations
import argparse, heapq, json
from foam import check
from frames import model


def runs(m, hidden=None, radius=4):
    """The known switches are removed. Each gap splits a path."""
    check(type(m) is int and m>=0 and type(radius) is int and radius>=0, "bad size")
    if hidden is None:
        hidden=range(1,m+1)
    a=list(hidden)
    check(all(type(i) is int and 1<=i<=m for i in a) and len(set(a))==len(a), "bad switch")
    h=set(a)
    if not h:
        return ()
    check(radius>=2, "no moving bit visible at this radius")
    step=2 if radius>=4 else m+1
    paths=[]
    for x in sorted(h):
        if x-step in h:
            continue
        row=[]
        while x in h:
            row.append(x)
            x+=step
        paths.append(tuple(row))
    return tuple(paths)


def deal(lengths,d):
    """Return a schedule if possible. Assign each capacity whole."""
    check(type(d) is int and d>=0, "bad number of checks")
    check(all(type(x) is int and x>0 for x in lengths),"empty group")
    if not lengths:
        return []
    if d<len(lengths)+1:
        return None
    left=[(-x,i) for i,x in enumerate(lengths)]
    heapq.heapify(left)
    rec=[]
    for j in reversed(range(d)):
        v,i=left[0]
        amount=min(-v,(1<<j)-1)
        rec.append((i,amount,j))
        heapq.heapreplace(left,(v+amount,i))
    return None if left[0][0]<0 else rec


def schedule(paths):
    lengths=list(map(len,paths))
    if not lengths:
        return []
    d=len(paths)+1
    while True:
        a=deal(lengths,d)
        if a is not None:
            return a
        d+=1


def fees(paths,e=1):
    check(type(e) is int and e>=0, "bad number of errors")
    n=sum(map(len,paths))
    return dict(adaptive_one=n+len(schedule(paths)),fixed=n*(e+1)+len(paths)*e)


def point(i):
    return 36+12*(i-1)


def one(i):
    return point(i)+4,point(i)+2


def two(i,j):
    check(i+2==j,"nonlocal comparison")
    return point(i)+9,point(j)+8


def direction(bit):
    """Noiseless. All three questions have boundary distance at most two."""
    def b(x,y):
        v=bit(x,y)
        check(type(v) is int and v in (0,1),"bad answer")
        return v
    if b(0,2):
        y=b(0,3)
        return ((7,3),(6,2))[y][b(2,19)]
    return 4*b(2,19)+b(16,19)


def bright(bit):
    """Select a bright same-face placement. Only the first is tested."""
    v=bit(4,4)
    check(type(v) is int and v in (0,1),"bad answer")
    return (4,4) if v else (22,22)


class Recorder:
    def __init__(self,bit):
        self.bit=bit
        self.log=[]

    def ask(self,i,j=0):
        a,b=two(i,j) if j else one(i)
        v=self.bit(a,b)
        check(type(v) is int and v in (0,1),"bad answer")
        self.log.append((a,b,v,i,j))
        # The pair returns equality. Flip its known sign, keeping each error.
        return v^int(bool(j))

    def close(self,out,e):
        errs=sum(v!=int(out[i]==out[j]) if j else v!=out[i] for a,b,v,i,j in self.log)
        check(errs<=e,"transcript exceeds the promised radius")
        return dict(sorted(out.items())),self.log


def adaptive(paths,bit):
    """P frame promised. One wrong answer may occur anywhere, including
    during confirmation. Unused turns can be skipped.
    """
    rec=Recorder(bit)
    z={}
    for path in paths:
        acc=0
        for k,i in enumerate(path):
            acc^=rec.ask(path[k-1],i) if k else rec.ask(i)
            z[i]=acc
    first=[0]*len(paths)
    for group,quota,spare in schedule(paths):
        if not quota:
            continue
        path=paths[group]
        lo=first[group]
        hi=lo+quota
        i=path[hi-1]
        if rec.ask(i)==z[i]:
            first[group]=hi
            continue
        # A wrong answer is now certain. Code hi means this very check
        # was wrong. Any code < hi gives the first flipped position.
        pivot=hi
        while lo<hi:
            check(spare>0,"insufficient reserve")
            spare-=1
            t=(lo+hi+1)//2
            i=path[t-1]
            if rec.ask(i)==z[i]:
                lo=t
            else:
                hi=t-1
        if lo<pivot:
            for i in path[lo:]:
                z[i]^=1
        break
    return rec.close(z,1)


def fixed_pairs(paths,e):
    out=[]
    for path in paths:
        cycle=[one(path[0])]+[two(x,y) for x,y in zip(path,path[1:])]+[one(path[-1])]
        out+=cycle*e+[one(i) for i in path]
    return out


def fixed(paths,bit,e=1):
    """For each letter, 2e+1 disjoint routes from the reference.
    A single answer can spoil at most one of these routes per letter.
    """
    check(type(e) is int and e>=0,"bad number of errors")
    rec=Recorder(bit)
    votes={}
    for path in paths:
        for i in path:
            votes[i]=0
        for _ in range(e):
            left=rec.ask(path[0])
            edges=[rec.ask(x,y) for x,y in zip(path,path[1:])]
            right=rec.ask(path[-1])
            votes[path[0]]+=left
            votes[path[-1]]+=right
            for j,x in enumerate(edges):
                left^=x
                votes[path[j+1]]+=left
            for j in reversed(range(len(edges))):
                right^=edges[j]
                votes[path[j]]+=right
        for i in path:
            votes[i]+=rec.ask(i)
    return rec.close({i:int(v>e) for i,v in votes.items()},e)


def test_reader(read,flips):
    """Only for the experiment. Errors are numbered from 1."""
    bad=set(flips)
    t=0
    def get(a,b):
        nonlocal t
        t+=1
        return read(a,b)^int(t in bad)
    return get


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--word",default="0100101101",help="binary word, only the experimenter sees it")
    p.add_argument("--radius",default=4,type=int)
    p.add_argument("--known",default="",help="comma-separated known switch indices starting at 1")
    p.add_argument("--flip",type=int,default=4,help="wrong answer at this step, 0 for none")
    args=p.parse_args()
    w=tuple(map(int,args.word))
    given=set(map(int,filter(None,args.known.split(","))))
    allpos=set(range(1,len(w)+1))
    check(given<=allpos,"bad known index")
    row=runs(len(w),allpos-given,args.radius)
    print(json.dumps(dict(groups=row,**fees(row),allocation=schedule(row))))
    table=model(2,w)
    for solve in [adaptive,fixed]:
        x,log=solve(row,test_reader(table.bit,[args.flip]))
        check(x=={i:w[i-1] for i in allpos-given},"incorrect")
        print(solve.__name__,len(log),x)
        print("two-dot questions and physical answers",[(a,b,v) for a,b,v,i,j in log])
