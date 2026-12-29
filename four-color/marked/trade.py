"""A thirteen-question / twenty-three-dot policy on the same twelve wires.

The generator sees only answers already given. The candidate list in recover()
decodes the completed transcript. No input identifier is visible to policy().
"""
from __future__ import annotations
import argparse
import hear as H
import listen as L


# For these forms, also used by Hear.issue, add the missing charge on wire 0.
COMMON={'0000':(), '0002':(8,), '0001':(2,11), '0100':(1,5),
        '0200':(2,3), '0010':(4,), '0020':(1,7), '1111':(2,), '1211':(5,)}
SPECIAL={(1,'1110'):(2,8), (1,'0120'):(1,6), (2,'1101'):(7,), (2,'1201'):(6,)}


def issue(r,w):
    if (r,w) in SPECIAL:
        edges=SPECIAL[r,w]
    else:
        b=COMMON[w]
        edges=(0,)*((-r-len(b))%3)+b
    p=tuple(edges.count(i)for i in range(12))
    if H.target(p)!=(r,*map(int,w)):raise ValueError('incorrect edges')
    return p


def known(r):
    for q in ('0001','0100','0200','0010','0020','1111'):
        yield r,q


def odd(r):
    # D=1 and the first three contribute odd parity relative to 0.
    m=1 if (yield r,'1111') else 2
    c=yield r,'00'+str(m)+'0'
    yield r,'0'+str(m)+'00'
    yield r,('00'+str(3-m)+'0' if c else '1211')


def twenty_seven():
    zero=yield 1,'0001'
    top=yield 1,'1110'
    if not zero:
        # D=2. The answer to 1110 is the complement of the three-place parity.
        m=2 if top else 1
        c=yield 1,'00'+str(m)+'0'
        yield 1,'0'+str(m)+'00'
        yield 1,('00'+str(3-m)+'0' if c else '0'+str(3-m)+'00')
    elif not top:
        # D=0. A,B,C use 0,1,2 exactly once each.
        b=yield 1,'0100'
        yield 1,'0010'
        yield 1,('0200' if b else '0020')
    else:
        # D=0. The three are either 000 or a zero and an equal nonzero pair.
        cross=yield 1,'0120'
        if cross:
            b=yield 1,'0100'
            yield 1,('0200' if b else '0010')
        else:
            yield 1,'0200'
            yield 1,'0010'


def policy():
    for r in (0,2):
        a=yield r,'0000'
        b=yield r,'0002'
        if a or b:
            yield from known(r)
            return
    if (yield 1,'0000'):
        yield 1,'0002'
        yield from known(1)
        return
    if (yield 0,'0001'):
        yield from odd(0)
        return
    if (yield 1,'0002'):
        yield from twenty_seven()
        return
    if (yield 2,'0010'):
        for w in ('1101','1201','0100','0020'):
            yield 2,w
        return
    if (yield 1,'0001'):
        yield from odd(1)
        return
    for w in ('1101','1201','0100'):
        yield 2,w


def hear(sensor):
    flow=policy()
    bit=None
    path=[]
    while True:
        try:r,w=flow.send(bit)
        except StopIteration:return path
        p=issue(r,w)
        bit=sensor(p)
        if type(bit)is not int or bit not in (0,1):raise ValueError('expected binary')
        path.append(((r,*map(int,w)),p,bit))


def recover(path):
    live=[L.back(i) for i in range(243)]
    for q,p,v in path:
        if H.target(p)!=q:raise ValueError('bad question')
        live=[x for x in live if H.projected(x,q)==v]
    if len(live)!=1:raise ValueError('record must determine exactly one state')
    return live[0]


def run(d):
    x=L.save(d)
    path=hear(lambda p:H.projected(x,H.target(p)))
    return recover(path),path


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('sheet',nargs='?',default='220010000')
    args=cli.parse_args()
    if len(args.sheet)!=9 or not set(args.sheet)<=set('012'):cli.error('need nine digits for edges 3 through 11')
    state,path=run(tuple(map(int,args.sheet)))
    for n,(q,d,v) in enumerate(path,1):print(n,q,'add edges',H.sequence(d),'->',v)
    print('state',state,'id',L.rank(state),'questions',len(path),'dots',sum(sum(d)for q,d,v in path))
