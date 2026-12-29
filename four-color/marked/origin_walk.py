"""Integer observations in moving frames. No four-color solver or graph library.

A positive step reference is a one-based record index; a negative one
traverses that record backwards. Vertex names are zero-based. The records
are observations supplied from outside. The two tests do not choose them.
"""
from collections import deque
from dataclasses import dataclass

from foam import check
from tours import align

Point = tuple[int,int]


def point(p):
    check(type(p) is tuple and len(p)==2 and all(type(x) is int for x in p),'integer pair required')
    return p


def minus(p,q):
    return (p[0]-q[0],p[1]-q[1])


def turn(p,t):
    """Rotate axes t quarter turns counterclockwise. The coordinate pair turns clockwise."""
    x,y = point(p)
    check(type(t) is int,'quarter turns required')
    return ((x,y),(y,-x),(-x,-y),(-y,x))[t%4]


def det(a,b):
    return a[0]*b[1]-a[1]*b[0]


def tag(p):
    x,y = point(p)
    return (x%2)+2*(y%2)


def norm(p):
    x,y = point(p)
    return x*x+y*y


@dataclass(frozen=True)
class Record:
    a: int
    b: int
    left: Point
    right: Point
    angle: int

    def local(self):
        return minus(point(self.right),point(self.left))

    def delta(self):
        return turn(self.local(),-self.angle)

    def agrees(self):
        """Works even if the quarter turns are forgotten."""
        return norm(self.local())%4==0


def observe(points,a,b,origin=(0,0),t=0):
    edge(len(points),a,b)
    def read(i):
        return turn(minus(point(points[i]),point(origin)),t)
    return Record(a,b,read(a),read(b),t)


def edge(n,a,b):
    check(all(type(i) is int and 0<=i<n for i in (a,b)) and a!=b,'edge')


def reverse(steps):
    return tuple(-i for i in reversed(steps))


def walk(records,steps):
    """Return the point names, total displacement, swept determinant and length parity.

    Swept determinant is a closed signed double area only for a consistent return.
    Length parity here counts steps whose squared lengths are nonzero modulo four.
    """
    nodes = []
    pos = (0,0)
    total = parity = 0
    for i in steps:
        check(type(i) is int and 1<=abs(i)<=len(records),'step index')
        z = records[abs(i)-1]
        a,b = (z.a,z.b) if i>0 else (z.b,z.a)
        if not nodes:
            nodes.append(a)
        check(nodes[-1]==a,'disconnected walk')
        nodes.append(b)
        dx,dy = z.delta()
        move = (dx,dy) if i>0 else (-dx,-dy)
        total += det(pos,move)
        pos = (pos[0]+move[0],pos[1]+move[1])
        parity ^= int(not z.agrees())
    return tuple(nodes),pos,total,parity


@dataclass(frozen=True)
class Trial:
    positions: tuple[Point,...]
    flips: tuple[int,...]
    labels: tuple[int,...]
    # A cycle with nonzero displacement or, secondarily, wrong area parity.
    reason: str
    cycle: tuple[int,...]


def orient(records,idx):
    """Give the unoriented obstruction from tours.align a traversal direction."""
    z = records[idx[0]]
    for start in (z.a,z.b):
        a = start
        result = []
        for i in idx:
            b,c = records[i].a,records[i].b
            if a==b:
                result.append(i+1)
                a = c
            elif a==c:
                result.append(-i-1)
                a = b
            else:
                break
        if len(result)==len(idx) and a==start:
            return tuple(result)
    raise ValueError('no closed traversal')


def test(n,records):
    """Check all recorded edges in linear graph operations, retaining parallel observations.

    To test a separate target graph, check that the records cover its edges.
    The unit for each connected component is the same. Origins are arbitrary.
    """
    check(type(n) is int and n>=0,'vertex count')
    adj = [[] for _ in range(n)]
    for i,z in enumerate(records,1):
        edge(n,z.a,z.b)
        dx,dy = z.delta()
        adj[z.a].append((z.b,i,dx,dy))
        adj[z.b].append((z.a,-i,-dx,-dy))
    pos = [None]*n
    prev = [None]*n

    def path(a):
        steps = []
        while prev[a] is not None:
            a,s = prev[a]
            steps.append(s)
        return tuple(reversed(steps))

    for root in range(n):
        if pos[root] is not None:
            continue
        pos[root] = (0,0)
        todo = deque([root])
        while todo:
            a = todo.popleft()
            for b,i,dx,dy in adj[a]:
                want = (pos[a][0]+dx,pos[a][1]+dy)
                if pos[b] is None:
                    pos[b],prev[b] = want,(a,i)
                    todo.append(b)
                elif pos[b]!=want:
                    return Trial((),(),(),'movement',path(a)+(i,)+reverse(path(b)))

    answer = align(n,[(z.a,z.b,int(z.agrees())) for z in records])
    if answer.conflict:
        return Trial(tuple(pos),(),(),'area',orient(records,answer.conflict))
    labels = tuple(tag(p)^f for p,f in zip(pos,answer.labels))
    check(all(labels[z.a]!=labels[z.b] for z in records),'bad repair')
    return Trial(tuple(pos),answer.labels,labels,'ok',())


def lift(points,labels,scale=None):
    """Rescale while preserving every strict turn. No three collinear assumption for turns."""
    check(len(points)==len(labels),'one label per point')
    check(all(type(x) is int and 0<=x<4 for x in labels),'two-bit labels')
    for p in points:
        point(p)
    m = max((max(col)-min(col) for col in zip(*points)),default=0)
    if scale is None:
        scale = 4*m+4
    check(type(scale) is int and scale%2==0 and scale>=4*m+3,'even scale too small')
    return tuple((scale*x+(w&1),scale*y+(w>>1)) for (x,y),w in zip(points,labels))
