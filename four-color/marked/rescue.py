"""Post-hoc diagnosis of the three misses in challenge.json.

No budget increase is credited to the original test. All reports retain the
same input rotation and edge identities. The bridge case changes the movie.
"""
from collections import Counter
from pathlib import Path
import json
from challenge import inputs, verify, key
from directions import search
from foam import check, faces, forms, reductions
from policy import trail
from spheres import relabel

BASE=Path(__file__).parent/'checks'


def bridges(g):
    return sorted({e for f in faces(g) for e,n in Counter(f).items() if n>1})


def replay(g,film):
    for m in film:
        g=dict(reductions(g))[tuple(m)]
        faces(g)
    check(not g, 'residual web')


def mark(g,film,width,limit):
    seeds,rows,_=forms(film)
    solution,states,cap=search(len(seeds),rows,width=width,limit=limit)
    if not solution:
        return None
    check(not cap,'inconsistent stop')
    replay(g,film)
    solution['assignment']=verify(g,film,solution)
    return dict(steps=film,seeds=seeds,factors=rows,states=states,width=width,
                limit=limit,solution=solution)


def first_defect(g,film):
    for i,m in enumerate(film):
        u=dict(reductions(g))[tuple(m)]
        if bridges(u):
            return i,g,u
        g=u
    raise ValueError('no bridge')


def source_zero(film):
    for j in reversed(range(len(film))):
        if 0 in forms(film[j:])[1]:
            return j
    raise ValueError('missing zero factor')


def diagnose():
    plan=json.loads((BASE/'challenge-plan.json').read_bytes())['items']
    records=json.loads((BASE/'challenge.json').read_bytes())['items']
    saved=[]
    for (tag,vs),p,row in zip(inputs(),plan,records,strict=True):
        if row['pairs']['status']=='hit':
            continue
        g=relabel(vs,p['seed'],p['mirror'])
        check(tag==p['tag']==row['tag'] and key(g)==p['key'],'different input')
        film=row['steps']
        seeds,fs,_=forms(film)
        if 0 not in fs:
            a=mark(g,film,2,4096)
            check(a is not None,'could not extend the sweep')
            print(tag,'unchanged movie, larger budget',a['states'])
            saved.append(dict(tag=tag,reason='budget',certificate=a))
            continue
        i,prior,bad=first_defect(g,film)
        j=source_zero(film)
        e=film[i][1]
        square,=[f for f in faces(prior) if e in f and len(f)==4]
        indices=[square[(square.index(e)+r)%4] for r in (1,3)]
        check(not bridges(g) and not bridges(prior),'bridge before deletion')
        defect=dict(first_move=i+1,deleted=e,bridges=bridges(bad),square=square,
                    zero_move=j+1,zero_step=film[j])
        answers=[]
        for move,rest in reductions(prior):
            if move[0]!='zip' or move[1] not in indices or bridges(rest):
                continue
            path=trail(rest,'geometry',0)
            if path['status']=='blocked':
                continue
            new=film[:i]+[move]+path['steps']
            a=mark(g,new,1,128)
            if a is not None:
                answers.append(a)
        check(len(answers)==2,'expected two local alternatives')
        print(tag,defect,'alternatives',[(a['steps'][i][1],a['states']) for a in answers])
        saved.append(dict(tag=tag,reason='bridge',details=defect,alternatives=answers))
    return saved


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    z=(json.dumps(diagnose(),separators=(',',':'))+'\n').encode()
    file=BASE/'rescue.json'
    if args.write:
        file.write_bytes(z)
    check(file.read_bytes()==z,'diagnosis mismatch')
    print('PASS post-hoc diagnosis')
