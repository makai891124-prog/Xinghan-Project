"""Judge a set of explicit cube tasks. No inference from natural language."""
from __future__ import annotations
import argparse

GOALS=('memory','printed','light','answers','both','original','outside','singles')
RULINGS=('works','questions','dots','blind')
CORNERS=(((12,24),(13,23)),((24,54),))+(((5,5),),)*3+((),(),())
TEST=(12,23)


def evaluate(n,m,goal):
    if any(type(i) is not int or i<0 for i in (n,m)):
        raise ValueError('expected two natural numbers')
    budgets=CORNERS[GOALS.index(goal)]
    if not budgets:return 'blind'
    fees=[b for a,b in budgets if a<=n]
    if not fees:return 'questions'
    return 'works' if min(fees)<=m else 'dots'


def compare(n,m,goals):
    goals=list(goals)
    if not goals:raise ValueError('no candidate task')
    out=[evaluate(n,m,g) for g in goals]
    for g,r in zip(goals,out):
        if r!=out[0]:return ('ask',goals[0],g)
    return ('clear',out[0])


def separates(n,m):
    return len(set(evaluate(n,m,g) for g in GOALS))==4


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('questions',type=int)
    p.add_argument('dots',type=int)
    p.add_argument('goals',nargs='+',choices=GOALS)
    r=p.parse_args()
    for n,m in dict.fromkeys([(r.questions,r.dots),TEST]):
        print(n,m,compare(n,m,r.goals))
        for g in r.goals:print(' ',g,evaluate(n,m,g))
