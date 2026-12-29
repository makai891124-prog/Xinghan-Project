"""Independent windows, earliest counterexamples, and same-sphere lamp tests."""
from itertools import product
from math import gcd
from random import Random

from foam import check
from latitude import compile_plan, turn
from check_latitude import verify_rows
from selector import Gate,encode,decode,first_loss,collision,blind,first_lamp,lamp_pair


def naive(w,p,q,W):
    changes=[0]+[int(i!=j) for i,j in zip(w,w[1:])]
    public=[]
    side=[]
    for i,b in enumerate(w):
        recent=changes[max(0,i-W+1):i+1]
        rank=1+sum(1 for d in recent if d<changes[i])
        show=q*rank>p*len(recent)
        public.append(b if show else None)
        alternatives=[]
        for x in (0,1):
            jump=int(i>0 and x!=w[i-1])
            will_show=q*(1+sum(1 for d in recent[:-1] if d<jump))>p*len(recent)
            alternatives.append(x if will_show else None)
        if alternatives[0]==alternatives[1]:
            side.append(b)
    return tuple(public),tuple(side)


def read(w,n):
    x,a=0,(1,1)
    for b in w:
        x=(x-b)%n
        a=turn(a,b)
    return x,a


def inspect(w,n):
    p,q=compile_plan(n,0,w,(1,1))
    i=len(w)*n
    return p[i]!=len(w)%2 and q[i]==1 and q[i+1]==0


def tested(w,args):
    p,s=encode(w,*args)
    check((p,s)==naive(w,*args),'rank or side')
    check(decode(p,s,*args)==w,'exact restoration')
    return p


def audit():
    params=examples=questions=0
    for q in range(1,8):
        for p in range(q+1):
            if gcd(p,q)!=1:continue
            for W in (1,2,3,4,6,8,16,32):
                params+=1
                args=(p,q,W)
                at=first_loss(*args)
                for k in range(7):
                    seen={}
                    for w in product((0,1),repeat=k):
                        visible=tested(w,args)
                        if at is None or k<at:check(visible not in seen,'early collision')
                        seen[visible]=w
                        questions+=1
                if at is None:
                    check(collision(*args) is None and blind(*args) is None,'never')
                    continue
                a,b=collision(*args)
                check(len(a)==len(b)==at and tested(a,args)==tested(b,args),'first')
                check(read(a,5)!=read(b,5),'different clocks')
                a,b=blind(*args)
                check(tested(a,args)==tested(b,args),'same output')
                check(len(a)==len(b) and sum(i!=j for i,j in zip(a,b))==1,'one step only')
                x,y=Gate(*args),Gate(*args)
                for i,j in zip(a,b):x.advance(i);y.advance(j)
                check(x.snapshot()==y.snapshot() and x.zeros==y.zeros,'control states must match')
                for t in product((0,1),repeat=4):
                    check(encode(a+t,*args)[0]==encode(b+t,*args)[0],'lookahead')
                examples+=1
    print('thresholds',params,'pairs',examples,'records',questions)


def lamps():
    maps=trials=0
    for W in (10,16,32):
        for n in range(3,52,2):
            a,b=lamp_pair(n)
            check(len(a)==len(b)==first_lamp(n),'height')
            check(tested(a,(1,2,W))==tested(b,(1,2,W)),'lamp primary')
            check(read(a,n)==(0,(1,1))!=read(b,n),'different final lamps')
            check(inspect(a,n) and not inspect(b,n),'face readings')
            if W==16 and n<=13:
                verify_rows(n,len(a)+1,0,a)
                verify_rows(n,len(b)+1,0,b)
            maps+=1
            if n<=9:
                for k in range(first_lamp(n)):
                    seen={}
                    for w in product((0,1),repeat=k):
                        v=naive(w,1,2,W)[0]
                        u=read(w,n)==(0,(1,1))
                        check(seen.setdefault(v,u)==u,'earlier hidden lamp')
                        trials+=1
    a,b=blind(1,2,16)
    t=(1,1,1,1,0,0)
    for v in (a+t,b+t):verify_rows(5,len(v)+1,0,v)
    check(inspect(a+t,5) and not inspect(b+t,5),'long same map')
    check(encode(a+t)[0]==encode(b+t)[0],'entire main channel')
    print('lamp pairs',maps,'shorter trials',trials)


def long():
    rng=Random(553)
    for _ in range(150):
        q=rng.randrange(1,387)
        p=rng.randrange(q+1)
        k=rng.randrange(40,321)
        w=tuple(rng.getrandbits(1) for _ in range(k))
        tested(w,(p,q,rng.randrange(1,80)))
    for f,args in ((first_loss,(1,0,5)),(decode,([None],[])),(decode,([0],[0])),
                   (encode,([1,2],)),(first_lamp,(6,)),(decode,([0,1,0,None],[]))):
        try:f(*args)
        except ValueError:continue
        raise AssertionError(f.__name__)
    print('PASS long 150, malformed 6')


if __name__=='__main__':
    audit()
    lamps()
    long()
