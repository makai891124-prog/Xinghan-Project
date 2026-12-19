"""All arithmetic is exact. Project on forbidden Walsh frequencies and check both optimizers."""
from r26parallel import N,cases,choose,repeat
from math import prod
import sympy as sp
from pathlib import Path
import json,sys
def run():
    if not __debug__:raise RuntimeError('Run without -O')
    base=Path(__file__).resolve().parent
    nums=set()
    for f in ['r26blue','r26tensorblue']:
        for row in json.loads((base/(f+'.json')).read_bytes())['groups']:
            for t in row:
                assert prod(t) not in nums and min(t)>109
                nums.add(prod(t))
    assert len(nums)==2150
    vals=json.loads((base/'r26parallel.json').read_bytes())['rows']
    j=0;res=[]
    for A in cases:
        T=choose(A);I=[t for t in T if prod(t)**2>N]
        R=2**len(A)
        for t in T:
            for a in vals[j]:
                n=prod(t)*a
                assert n not in nums
                nums.add(n)
            j+=1
        v=sp.ones(len(I),1)
        M=sp.Matrix([[(-1)**len(set(s)&set(t)) for s in I] for t in T])
        assert M.T*M+v*v.T==R*sp.eye(len(I))
        for deg in range(3):
            q=sum(len(t)<=deg for t in T)
            B=M[:q,:]
            V=B.nullspace() if q else []
            x=v
            if q and V:
                Z=sp.Matrix.hstack(*V)
                x=Z*(Z.T*Z).inv()*Z.T*v
            elif q:x=0*v
            g=sum(x)
            assert g==x.dot(x) and B*x==sp.zeros(q,1)
            # solve the affine constraints: Fourier coefficients at all forbidden modes are zero
            y=M[q:,:]*x/(g-R)
            H=B.T.gauss_jordan_solve(-v-M[q:,:].T*y)[0]
            assert v+B.T*H+M[q:,:].T*y==sp.zeros(len(I),1)
            assert y.dot(y)==g/(R-g)
            assert (g>0)==(prod(sorted(A)[:len(A)-deg])**2>N)
            res.append([len(A),deg,str(g),str(repeat(A)*g/(R-g))])
    assert len(nums)==20874
    E=sum(sp.Rational(z[-1]) for z in res if z[1]==0)+4+sp.Rational(400,29)
    assert E==sp.Rational(27676856,1153243)
    obj={'cells':res,'different_outer_primes':len(nums),'combined_lower_bound':str(E)}
    print(obj)
    file=Path(__file__).with_suffix('.json')
    if '--create' in sys.argv:file.write_text(json.dumps(obj,indent=2)+'\n','utf8')
    else:assert obj==json.loads(file.read_bytes())
if __name__=='__main__':run()
