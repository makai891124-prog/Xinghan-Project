"""Actual singleton and over-budget pair labels. Test vertex cover exactly through 7."""
from r14measure import build, rows, cases
from itertools import combinations
from pathlib import Path
import json,sys
def cover(edges,k):
    if not edges:return []
    if not k:return None
    for x in edges[0]:
        s=cover([e for e in edges if x not in e],k-1)
        if s is not None:return [x]+s
    return None
def run():
    a=build(max(cases))
    L=[]
    for n in cases:
        R=rows(n,a)
        V=[q for q in sorted(R) if not a[q//2]]
        E=[(x,y) for x,y in combinations(V,2) if (x*y)**2>n and x*y in R]
        row=[n,len(V),len(E)]
        for m in (1,2,4,8):
            e=[(x,y) for x,y in E if min(R[x][2],R[y][2],R[x*y][2])>=m]
            bound=8//m
            t=next((k for k in range(bound) if cover(e,k) is not None),bound)
            row.append([m,len(e),t])
        L.append(row)
    return L
if __name__=='__main__':
    p=Path(__file__).with_suffix('.json')
    L=run()
    print(L)
    if '--emit' in sys.argv:p.write_bytes((json.dumps(L)+'\n').encode())
    else:assert json.loads(p.read_bytes())==L
