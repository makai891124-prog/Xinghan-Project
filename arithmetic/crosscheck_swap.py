"""Independent projected matrix check for both samples and the union."""
from pathlib import Path
from math import prod
from sympy import Matrix,ones,Rational
from collections import Counter
import json
def calc(first,extra):
    n=first['N']
    u=first['U']
    def rows(g):
        return {n-prod(r):prod(p for p in r if p<=u) for row in g for r in row}
    a=rows(first['groups']);c=rows(extra['groups'])
    projected={v//97 if v%97==0 else v for v in c.values()}
    b={k:v for k,v in a.items() if (v//97 if v%97==0 else v) not in projected}
    b.update(c)
    ds=[1]
    for p in (7,11,13,17,97,733,739,1381,1399):
        ds+=[x*p for x in ds if (x*p)**2<=n]
    for records,expect in zip((a,b,a|b),(Rational(144,65),0,Rational(144,65))):
        hist=Counter(records.values())
        assert set(hist.values())=={9}
        labels=list(hist)
        mat=Matrix([[int(y%d==0) for d in ds[1:] if any(x%d==0 for x in labels)] for y in labels])
        target=ones(len(hist),1)
        dual=mat.T.nullspace()
        if dual:
            w=Matrix.hstack(*dual)
            res=w*(w.T*w).inv()*w.T*target
        else:res=0*target
        assert (mat.T*res).is_zero_matrix
        val=9*res.dot(res)
        print(len(records),len(hist),mat.cols,'rank',len(hist)-len(dual),'minimum',val)
        assert val==expect
if __name__=='__main__':
    p=Path(__file__).parent
    calc(*[json.loads((p/f).read_bytes()) for f in ('r27cube.json','r27swap.json')])
