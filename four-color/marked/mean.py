"""Three stopping rules for unit probes. Each rule sees only the replies."""
from __future__ import annotations
import argparse
import faces
import listen

LIGHT=(0,4,8,1,3)
SHEET=(0,1,6,9,3)
BOTH=faces.BASIS
DECK=tuple(range(2,243,3))


def play(task,lamp):
    order={'light':LIGHT,'answers':SHEET,'both':BOTH}[task]
    path=[]
    for e in order:
        if task=='answers' and len(path)==4 and not any(b for _,b in path):break
        x=lamp(e)
        if type(x)is not int or x not in (0,1):raise ValueError('lamp must give 0 or 1')
        path.append((e,x))
        if task=='light' and x:break
    if task=='light':
        if not path[-1][1]:raise ValueError('record cannot come from group 2')
        return path,None
    full=path if len(path)==5 else path+[(order[-1],1)]
    p,part=faces.recover(full)
    if len(set(part))!=1 or not any(p):raise ValueError('invalid replies')
    return path,faces.answers(p)


def example(i):
    if i not in DECK:raise ValueError('use a memory id in 2,5,8,...,242')
    f=faces.picture(listen.back(i))
    w=faces.answers(f)
    return {task:play(task,w.__getitem__) for task in ('light','answers','both')}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('i',nargs='?',default=14,type=int)
    a=p.parse_args()
    for k,(v,w) in example(a.i).items():
        print(k,v,'length',len(v),'complete sheet',w)
