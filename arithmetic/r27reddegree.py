"""An exact small-centre experiment. Does not enter the asymptotic proof."""
from collections import Counter
from itertools import combinations
from math import prod,gcd
import sympy as sp
def run():
    if not __debug__: raise RuntimeError("Run without -O")
    N=23276; mods=(8,9,5,7,11)
    assert all(gcd(j,k)==1 for j,k in combinations(mods,2)) and prod(mods)>N
    def value(z):
        f=sp.factorint(z)
        return (-1)**len(f) if min(f)>11 and max(f.values())==1 and len(f)>1 else 0
    rows=[(p,value(p)*value(N-p)) for p in range(2*N//5+1,3*N//5+1)]
    rows=[(p,y) for p,y in rows if y]
    print(len(rows),Counter(y for p,y in rows))
    assert len(rows)==70 and Counter(y for p,y in rows)=={1:60,-1:10}
    Y=sp.Matrix([y for p,y in rows])
    for d in (1,2):
        columns=[]
        for M in combinations(mods,d):
            q=prod(M)
            for a in sorted({p%q for p,y in rows}):
                columns.append([int(p%q==a) for p,y in rows])
        mat=sp.Matrix(columns).T
        piv=list(mat.rref()[1])
        B=mat[:,piv]
        residual=Y-B*((B.T*B).inv()*(B.T*Y))
        assert residual.T*mat==sp.zeros(1,mat.cols)
        val=residual.dot(residual)
        print("degree",d,"rank",B.cols,"sum",val,"mean",val/len(rows))
        if d==1:assert B.cols==21 and val==sp.Rational(1177791104,41631593)
        if d==2:assert B.cols==70 and val==0
if __name__=='__main__':run()

