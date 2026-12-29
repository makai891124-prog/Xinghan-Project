"""From a punctured cube's memory to six face bits, and all the way back.

Order of faces: left, right, top, bottom, exterior, interior.
Both uniform assignments are excluded. Only relative bits are visible.
"""
from __future__ import annotations
import argparse
import listen as L

P=(0,2,1)
SIDES=((2,4),(4,0),(0,2),(4,1),(3,4),(1,2),
       (1,3),(0,3),(2,5),(5,1),(3,5),(5,0))
BASIS=(1,2,3,7,11)


def bits(f):
    f=tuple(f)
    if len(f)!=6 or any(type(x)is not int or x not in (0,1) for x in f):
        raise ValueError('expected six face bits')
    return f


def normalize(f):
    f=bits(f)
    return tuple(x^f[0] for x in f)


def picture(x):
    r,a,b,c,d=L.digits(x,5)
    if r!=2:raise ValueError('group 2 only')
    def y(i):return sum(t!=i for t in (a,b,c,d))%2
    base=(0,y(1),y(2))
    return tuple(t for i,u,s in zip(P,(b,c,d),base) for t in (s,s^(i!=u)))


def answers(f):
    f=bits(f)
    return tuple(f[i]^f[j] for i,j in SIDES)


def solve(f):
    """Generate only the compatible states by choosing the free coordinates."""
    f=bits(f)
    m={i:f[t]^f[t+1] for i,t in zip(P,(0,2,4))}
    y={i:f[(t+2)%6]^f[(t+4)%6] for i,t in zip(P,(0,2,4))}
    active=tuple(i for i in P if m[i])
    def state(a,u):return (2,a,*(u[i] for i in P))
    if not active:
        if any(y.values()):
            a,=(i for i in P if not y[i])
            yield state(a,{i:i for i in P})
    elif len(active)==1:
        i,=active
        j,k=(t for t in P if t!=i)
        for a in P:
            if (a!=i)==y[i]:continue
            # Equation j fixes whether u_i is different from j.
            v=y[j]^(a!=j)^1
            yield state(a,{i:k if v else j,j:j,k:k})
    else:
        i,j=active[:2]
        k,=(t for t in P if t not in (i,j))
        for a in P:
            for w in ((i,j) if m[k] else (k,)):
                # Equation i fixes u_j, equation j fixes u_i.
                v=y[i]^(a!=i)^1^(w!=i)
                u=y[j]^(a!=j)^1^(w!=j)
                yield state(a,{i:k if u else j,j:k if v else i,k:w})


def recover(observed):
    """Propagate parity along observed wires. Guess no relative bit between components.

    Return a reference assignment and component indices; toggle whole components
    for all other solutions of the observed equations, then exclude constants.
    """
    graph=[[] for _ in range(6)]
    for e,z in observed:
        if type(e)is not int or not 0<=e<12 or type(z)is not int or z not in (0,1):
            raise ValueError('expected a wire number and bit')
        i,j=SIDES[e]
        graph[i].append((j,z))
        graph[j].append((i,z))
    f=[None]*6
    part=[None]*6
    for start in range(6):
        if f[start] is not None:continue
        f[start]=0
        part[start]=start
        todo=[start]
        while todo:
            i=todo.pop()
            for j,z in graph[i]:
                if f[j] is None:
                    f[j]=f[i]^z
                    part[j]=start
                    todo.append(j)
                elif f[j]!=(f[i]^z):
                    raise ValueError('conflict on a cycle')
    return tuple(f),tuple(part)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('flags',nargs='?',default='010101',help='six bits, left/right/top/bottom/exterior/interior')
    flags=cli.parse_args().flags
    if len(flags)!=6 or set(flags)-set('01'):cli.error('six bits required')
    f=tuple(map(int,flags))
    a=answers(f)
    print('normalized',normalize(f),'answers',a)
    print('five probes',[(e,a[e]) for e in BASIS])
    print('recovered',recover((e,a[e]) for e in BASIS)[0])
    xs=sorted(map(L.rank,solve(f)))
    print('memory numbers',xs)
    for i in xs:print(i,L.back(i),L.fill(L.back(i)))
