"""Adaptive identification on fresh copies of a punctured cube dot sheet.

All questions are measurements on the original twelve-edge cube. The chooser
sees only one new bit at each step. No table of candidate states is needed.
"""
from __future__ import annotations
import argparse
import listen as L


def five_edge(q):
    """The exact realization in Lean Hear.make, cap first."""
    return (0,0,0)+L.fill(tuple(-x%3 for x in L.digits(q,5)))


def target(d):
    d=L.digits(d,12)
    return ((-sum(d))%3,)+tuple((d[2]-d[1]-j)%3 for j in L.save(d[3:])[1:])


def compact(q):
    """One of two opposite columns for each difference, then adjust the three ports."""
    r,i,j,k,t=L.digits(q,5)
    d=[0]*12
    for v,x,y in [(j,3,5),(k,7,4),(t,8,11)]:
        gap=(i-v)%3
        if gap:d[x if gap==1 else y]=1
    gap=(-i-L.save(d[3:])[1])%3
    if gap:d[gap]=1
    d[0]=(-r-sum(d))%3
    return tuple(d)


def projected(x,q):
    return int(x[0]==q[0] and sum(a!=b for a,b in zip(x[1:],q[1:]))%2)


def recover_digit(a,b,c):
    # Compare three forms, the same nuisance bit occurs in all of them.
    if a==c:return 1
    if a==b:return 2
    return 0


def identify(sensor,realize=compact):
    """sensor is called on an added point vector of length 12, not a state ID."""
    history=[]
    def look(r,i,j,k,t):
        q=r,i,j,k,t
        probe=realize(q)
        if target(probe)!=q:raise ValueError('wrong realization')
        bit=sensor(probe)
        if type(bit) is not int or bit not in (0,1):raise ValueError('expected a single bit')
        history.append((q,probe,bit))
        return bit
    def finish(x):
        if not all(projected(x,q)==bit for q,d,bit in history):
            raise ValueError('no noiseless record is consistent with this transcript')
        return x,history
    for r in range(3):
        a=look(r,0,0,0,0)
        b=look(r,0,0,0,1)
        if a or b:
            t=recover_digit(a,b,look(r,0,0,0,2))
            i=recover_digit(a,look(r,1,0,0,0),look(r,2,0,0,0))
            j=recover_digit(a,look(r,0,1,0,0),look(r,0,2,0,0))
            top=look(r,1,1,1,1)
            k0=a^(i!=0)^(j!=0)^(t!=0)
            k1=top^(i!=1)^(j!=1)^(t!=1)
            k=0 if not k0 else 1 if not k1 else 2
            return finish((r,i,j,k,t))

    # All six initial lights are dark. In the correct group the final
    # hidden digit must be 2, so the third test in that group will light.
    r=0 if look(0,0,0,0,2) else 1 if look(1,0,0,0,2) else 2
    m=2 if look(r,1,1,1,0) else 1
    u=3-m
    k_diff=look(r,0,0,m,0)
    j_diff=look(r,0,m,0,0)
    value=look(r,m,m,u,0) if k_diff else look(r,m,u,m,0)
    j=(m if value else 0) if j_diff else u
    k=(m if value else 0) if k_diff else u
    i0=1^(j!=0)^(k!=0)
    im=1^(j!=m)^(k!=m)
    i=0 if not i0 else m if not im else u
    return finish((r,i,j,k,2))


def small(sensor,realize=compact):
    """Adaptive twelve questions, reusing the cheap columns of the same graph."""
    path=[]
    def look(r,a,b,c,d):
        q=r,a,b,c,d
        p=realize(q)
        if target(p)!=q:raise ValueError('wrong realization')
        y=sensor(p)
        if type(y)is not int or y not in (0,1):raise ValueError('expected binary')
        path.append((q,p,y))
        return y
    def finish(x):
        if not all(projected(x,q)==v for q,d,v in path):
            raise ValueError('inconsistent answers')
        return x,path
    for r in (0,2,1):
        a=look(r,0,0,0,0)
        c=look(r,0,0,0,2)
        if a or c:
            t=recover_digit(a,look(r,0,0,0,1),c)
            j=recover_digit(a,look(r,0,1,0,0),look(r,0,2,0,0))
            k=recover_digit(a,look(r,0,0,1,0),look(r,0,0,2,0))
            top=look(r,1,1,1,1)
            i0=a^(j!=0)^(k!=0)^(t!=0)
            i1=top^(j!=1)^(k!=1)^(t!=1)
            return finish((r,0 if not i0 else 1 if not i1 else 2,j,k,t))
    r=0 if look(0,0,0,0,1) else 1 if look(1,0,0,0,1) else 2
    top=look(r,1,1,1,1)
    m=1 if top else 2
    u=3-m
    k_diff=look(r,0,0,m,0)
    j_diff=look(r,0,m,0,0)
    value=(look(r,0,0,u,0)^k_diff) if k_diff else (look(r,1,2,1,1)^top)
    j=(m if value else 0) if j_diff else u
    k=(m if value else 0) if k_diff else u
    i0=1^(j!=0)^(k!=0)
    im=1^(j!=m)^(k!=m)
    return finish((r,0 if not i0 else m if not im else u,j,k,1))


def economical(d):
    x=L.save(d)
    return small(lambda p:projected(x,target(p)))


def run(d,realize=compact):
    """Example oracle. The chooser only receives the result of each call."""
    x=L.save(d)
    return identify(lambda p:projected(x,target(p)),realize)


def sequence(d):
    return tuple(i for i,n in enumerate(d) for _ in range(n))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sheet',nargs='?',default='100000000')
    parser.add_argument('--plain',action='store_true',help='use the five-edge write directly')
    parser.add_argument('--original',action='store_true',help='initial tree with compact probes')
    args=parser.parse_args()
    if len(args.sheet)!=9 or not set(args.sheet)<=set('012'):parser.error('need nine digits from 012, for edges 3..11')
    d=tuple(map(int,args.sheet))
    state,path=run(d,five_edge if args.plain else compact) if args.plain or args.original else economical(d)
    for j,(q,d,v) in enumerate(path,1):print(j,q,'add edges',sequence(d),'->',v)
    print('state',state,'id',L.rank(state),'questions',len(path),'dots',sum(sum(d)for q,d,v in path))
