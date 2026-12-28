"""Binary questions with faulty replies. No oracle for the hidden label is used
by the reader. Standard library only. See fault.md and fault-proof.md.
"""
from __future__ import annotations
import argparse
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from pathlib import Path
import json

BASE=Path(__file__).resolve().parent
data=json.loads((BASE/"checks/contact.json").read_bytes())
kinds=tuple(t["kind"] for t in data["types"])
grid=data["vertex"]["grid"]
ask={(x,y):int(grid[i][j]) for i,x in enumerate(kinds) for j,y in enumerate(kinds)}
eight=("3","0","2A","2B","2C","1A","1B","1C")

def need(r:int,width:int=1,fixed:bool=False)->int:
    if width not in (1,2) or r<0: raise ValueError("width 1 or 2 and nonnegative budget required")
    if fixed:return 8*(2*r+1) if width==1 else 8*(r+1)
    return 5*(r//width+1)+r%width

@dataclass(frozen=True)
class Reader:
    """Standard binary strategy. Opposite reports can be deleted in pairs.
    A mixed two-bit output doesn't advance this strategy.
    """
    e:int
    stage:str="split"
    want:int=0
    count:int=0
    tail:tuple=()

    def question(self):
        if self.stage=="split":return "1*"
        if self.stage=="left":return "1A"
        if self.stage=="right":return "1B"
        return self.tail[0] if self.tail else None

    def step(self,b:int)->Reader:
        e,s,i=self.e,self.stage,self.count
        assert b in (0,1) and self.question() and i<=e
        if b!=self.want and i:
            assert e>0
            return Reader(e-1,s,self.want,i-1,self.tail)
        if s!="plain" and b!=self.want:
            if s=="split":return Reader(e,"left",1)
            if s=="left":return Reader(e,"right",1)
            # Reports 1*=yes and 1A=1B=no cannot all be true.
            assert e>0
            return Reader(e-1)
        if i+1<e+1:return Reader(e,s,b,i+1,self.tail)
        if s=="split":return Reader(e,"plain",tail=("2A","2B","?"))
        if s=="left":return Reader(e,"plain",tail=("1B","1C","0"))
        if s=="right":
            # Keep the previous 'no' to 1A, even if it was incorrect.
            return Reader(e,"plain",tail=("1A","1C","0")).step(0)
        rest=self.tail[1:]
        if self.tail[0]=="2A":rest=("2B","2C" if b else "3")
        return Reader(e,"plain",tail=rest)

@dataclass(frozen=True)
class Test:
    r:int
    width:int
    left:int
    state:Reader
    cost:tuple[int,...]

    @classmethod
    def new(cls,r=1,width=1):
        return cls(r,width,need(r,width),Reader(r//width),(0,)*len(kinds))

    def candidates(self):
        return tuple(x for x,n in zip(kinds,self.cost) if n<=self.r)

    def question(self):
        if len(self.candidates())<=1:return None
        q=self.state.question()
        if not q or self.left<=0:raise ArithmeticError("ambiguous after budget")
        return q

    def read(self,ys:str):
        if len(ys)!=self.width or set(ys)-set("01"):raise ValueError("invalid output")
        q=self.question()
        if q is None:raise ValueError("already finished")
        costs=tuple(n+sum(int(d)!=ask[x,q] for d in ys) for n,x in zip(self.cost,kinds))
        s=self.state
        if min(costs)<=self.r and ys[0]==ys[-1] and sum(n<=self.r for n in costs)>1:
            s=s.step(int(ys[0]))
        return Test(self.r,self.width,self.left-1,s,costs)

def demo(label,r,width,flips):
    if len(set(flips))!=len(flips) or len(flips)>r or any(
        t<1 or t>width*need(r,width) for t in flips):
        raise ValueError("choose distinct flip positions within the allowance and time")
    process=Test.new(r,width)
    print("hidden",label,"allowed",r,"deadline",process.left)
    pending=set(flips)
    while q:=process.question():
        k=need(r,width)-process.left
        y=""
        for j in range(1,width+1):
            t=k*width+j
            y+=str(ask[label,q]^int(t in pending))
            pending.discard(t)
        process=process.read(y)
        print(k+1,q,y," ".join(process.candidates()))
    assert process.candidates()==(label,)
    print("recovered",label,"unused flip positions",sorted(pending))

def verify(r,width):
    """All possible reply paths respecting the allowance, merging identical states.
    A second shortest-distance check handles the fixed list without enumerating errors.
    """
    outputs=tuple("".join(w) for w in product("01",repeat=width))
    @lru_cache(None)
    def walk(proc):
        q=proc.question()
        if not q:
            assert len(proc.candidates())==1
            return 0,1
        peak=branches=0
        for y in outputs:
            child=proc.read(y)
            if not child.candidates():continue
            tail,n=walk(child)
            peak=max(peak,1+tail)
            branches+=n
        assert branches
        return peak,branches
    worst,count=walk(Test.new(r,width))
    assert worst==need(r,width)
    fixed=eight*(need(r,width,True)//8)
    dist=min(width*sum(ask[x,q]!=ask[z,q] for q in fixed)
             for x in kinds for z in kinds if x!=z)
    assert dist>2*r
    n=walk.cache_info().currsize
    walk.cache_clear()
    return width,r,worst,len(fixed),dist,count,n

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--label",choices=kinds)
    p.add_argument("--width",choices=(1,2),type=int,default=1)
    p.add_argument("--budget",type=int,default=1)
    p.add_argument("--flip",type=int,nargs="*",default=[])
    args=p.parse_args()
    if not __debug__:raise SystemExit("run without -O")
    if args.label:demo(args.label,args.budget,args.width,args.flip)
    else:
        print("width errors adaptive fixed distance transcripts distinct_states")
        for w,rmax in ((1,3),(2,5)):
            for r in range(rmax+1):print(*verify(r,w))
        print("PASS finite fault replay")
if __name__=="__main__":main()
