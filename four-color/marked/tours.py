"""Sign alignment, cyclic parity and exact certificates for partial observations.

The sign -1 encodes one; +1 encodes zero. Alignment is an observation
convention. The underlying foam values themselves are never overwritten.
"""
from collections import deque
from dataclasses import dataclass

from exchange import shortest,join
from foam import check


@dataclass(frozen=True)
class Answer:
    labels: tuple[int,...]
    parts: tuple[int,...]
    # A cycle of edge indices in traversal order. Repeat visits are allowed.
    conflict: tuple[int,...] = ()

    def ask(self,i,j):
        if self.conflict:
            raise ValueError('inconsistent observations')
        if self.parts[i]!=self.parts[j]:
            return None
        return self.labels[i]^self.labels[j]


def align(n,readings):
    """Solve f[a] XOR f[b] = bit on every observed pair, including repeated edges."""
    check(type(n) is int and n>=0,'number of slots')
    adj = [[] for _ in range(n)]
    for i,(a,b,x) in enumerate(readings):
        check(all(type(p) is int and 0<=p<n for p in (a,b)) and x in (0,1),'invalid reading')
        adj[a].append((b,x,i))
        adj[b].append((a,x,i))
    part = [-1]*n
    label = [0]*n
    parent = [None]*n

    def back(j):
        path = []
        while parent[j] is not None:
            j,e = parent[j]
            path.append(e)
        return path

    for r in range(n):
        if part[r]!=-1:
            continue
        part[r] = r
        queue = deque([r])
        while queue:
            a = queue.popleft()
            for b,x,i in adj[a]:
                want = label[a]^x
                if part[b]==-1:
                    part[b],label[b],parent[b] = r,want,(a,i)
                    queue.append(b)
                elif label[b]!=want:
                    path = back(a)[::-1]+[i]+back(b)
                    return Answer((),(),tuple(path))
    return Answer(tuple(label),tuple(part))


def bit(w,i,j):
    return w[i]>>j&1


def anchored(w,r):
    """All triangles through r, extended by a zero row and column at r."""
    return tuple(sum((bit(w,r,i)^bit(w,i,j)^bit(w,j,r))<<j for j in range(len(w)))
                 for i in range(len(w)))


def shortest_history(w,r=0):
    """Minimum number of integer planes for all circuit signs."""
    check(0<=r<len(w),'bad anchor')
    return shortest(anchored(w,r))


def winner(n,pair_read,triangle_read,r=0):
    """Return a lit pair or None. Inputs must be two views of the same table.

    With nonconstant holonomy, at most two raw pair probes are used.
    Building the supplied loop oracle is a separate cost.
    """
    others = [i for i in range(n) if i!=r]
    for k,i in enumerate(others):
        for j in others[k+1:]:
            if triangle_read(r,i,j):
                if pair_read(r,i):
                    return (r,i)
                if pair_read(i,j):
                    return (i,j)
                return (j,r)
    return next(((r,i) for i in others if pair_read(r,i)),None)


def twice(points):
    """Signed shoelace sum. Close the last segment back to the starting point."""
    return sum(x*b-a*y for (x,y),(a,b) in zip(points,points[1:]+points[:1]))


def read_history(layers,indices):
    return sum(twice([(u>>i&1,v>>i&1) for i in indices]) for u,v in layers)%2


def exact_for(w,layers,scope):
    """The reference comes from the external evaluator. Check the stated scope only."""
    rep = join(layers,len(w))
    if scope=='raw':
        return rep==w
    if scope=='loops':
        return not w or anchored(rep,0)==anchored(w,0)
    raise ValueError('unknown scope')
