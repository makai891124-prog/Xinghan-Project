import sympy as s,json
from pathlib import Path
d=Path(__file__).resolve().parent
v=json.loads((d/'r25large.json').read_bytes())
if not __debug__:raise RuntimeError('No -O')
assert all(s.isprime(int(k)) for k in v['proofs'])
for g in v['groups']:
 axes=sorted(set(a for f in g for a in f if a**3<=v['N']))
 A=s.Matrix([[int(a in f) for a in axes] for f in g])
 R=A.row_join(s.ones(len(g),1))
 A1=A[:,list(A.rref()[1])]
 y=s.ones(len(g),1)
 t=y-A1*(A1.T*A1).inv()*A1.T*y
 print('independent exact least squares',len(g),A1.cols,R.rank(),t.dot(t))
 assert t.dot(t)==2
