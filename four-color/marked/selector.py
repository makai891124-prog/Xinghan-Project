"""Binary shadow of a causal rank selector, with an unframed helper bit stream.

The main token is 0, 1 or None. Clock order is chronological. Exact integer thresholds
avoid floating point tie changes. The decoder starts with an empty history.
"""
from collections import deque
from foam import check
from recall import bits


def legal(p,q,width):
    check(type(p) is type(q) is type(width) is int,'integers required')
    check(width>=1 and q>0 and 0<=p<=q,'window or ratio')


def first_loss(p,q,width):
    """First length where two histories can have the same primary record."""
    legal(p,q,width)
    if p==q:
        return 1
    if p*width<q:
        return None
    if p*width<2*q:
        return width+1
    return (2*q+p-1)//p


def first_lamp(n):
    """Half threshold and width >= 10 only."""
    check(type(n) is int and n>=3 and n%2,'odd n')
    return n+n%4


class Gate:
    def __init__(self,p,q,width):
        legal(p,q,width)
        self.p,self.q,self.width=p,q,width
        self.previous=None
        self.past=deque()
        self.zeros=0

    def jump(self,b):
        return int(self.previous is not None and self.previous!=b)

    def predict(self,b):
        rank=1+self.jump(b)*self.zeros
        return b if self.q*rank>self.p*(1+len(self.past)) else None

    def advance(self,b):
        d=self.jump(b)
        self.past.append(d)
        self.zeros+=1-d
        if len(self.past)==self.width:
            self.zeros-=1-self.past.popleft()
        self.previous=b

    def snapshot(self):
        return (self.previous,tuple(self.past))


def encode(w,p=1,q=2,width=16):
    g=Gate(p,q,width)
    public,side=[],[]
    for b in bits(w):
        x,y=g.predict(0),g.predict(1)
        public.append((x,y)[b])
        if x==y:
            side.append(b)
        g.advance(b)
    return tuple(public),tuple(side)


def decode(public,side,p=1,q=2,width=16):
    g=Gate(p,q,width)
    side=bits(side)
    out=[]
    used=0
    for tag in public:
        check(tag is None or (type(tag) is int and tag in (0,1)),'unknown symbol')
        choices=[b for b in (0,1) if g.predict(b)==tag]
        check(choices,'impossible symbol')
        if len(choices)==2:
            check(used<len(side),'missing side bit')
            d=side[used]
            used+=1
        else:
            d=choices[0]
        out.append(d)
        g.advance(d)
    check(used==len(side),'extra bits')
    return tuple(out)


def collision(p,q,width):
    at=first_loss(p,q,width)
    if at is None:
        return None
    front=tuple(i%2 for i in range(at-1))
    return front+(0,),front+(1,)


def blind(p,q,width):
    """Return same-record words with the same control memory, but distinct clocks."""
    pair=collision(p,q,width)
    if pair is None:
        return None
    x,y=pair
    last=x[-2] if len(x)>=2 else 0
    return x+(last,)*width,y+(last,)*width


def lamp_pair(n):
    first_lamp(n)
    if n==3:
        return ((0,0,1,0,1,1),(0,0,1,0,1,0))
    if n%4==1:
        return ((1,0,1,1,1,1)+(1,)*(n-5),(1,0,1,0,1,1)+(1,)*(n-5))
    return ((1,1,0,1,0,0,1,1,1,1)+(1,)*(n-7),(1,1,0,1,0,0,1,0,1,1)+(1,)*(n-7))


def text(xs):
    return ''.join('-' if d is None else str(d) for d in xs)


if __name__=='__main__':
    for a,b in (collision(1,2,16),lamp_pair(5),blind(1,2,16)):
        for w in (a,b):
            t,s=encode(w)
            print(text(w),'->',text(t),'+',text(s))
