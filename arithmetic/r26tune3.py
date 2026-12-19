from r26bern import *
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
o=json.loads((D/'r26polys2.json').read_bytes())
data=np.load(D/'r26act2.npz')
M=data['A'];V=data['obj'];rhs=data['b']
a=len(P)
def val(o):return np.array(o['p']+sum(o['b'],[]))/o['den']
def dump(z):
 w=[int(round(x*o['den'])) for x in z];o['p']=w[:a];i=a
 for k,B in enumerate(o['b']):
    o['b'][k]=w[i:i+len(B)]
    i+=len(B)
def row(box,z,u,v):
 b,h,n,j,fac,shift,lim,rect=box
 x=z+shift*(o['t']/H-u)
 y=u+v
 r=np.zeros(len(V))
 r[:a]=[x**i*y**m*n**k/fac for i,m,k in P]
 if b:
    pos=a+sum(map(len,o['b'][:b-1]))
    for i,((l,m,k),inner) in enumerate(features(h)):
       r[pos+i]=-x**l*(u if inner else y)**m*(j if inner else n)**k
 return r
o['t']=12400
eps=Q(1,80000)
for rd in range(100):
 extra=[];ex=[];total=0;score=V@val(o)
 for ib,box in enumerate(boxes(o['t'],o['sz'])):
   nodes,r=search(o,box,eps,False)
   total+=nodes
   if r:
     ww=row(box,*r[1:])
     assert abs(ww@val(o)-r[0])<1.e-6,(r,ww@val(o),box)
     extra.append(ww);ex.append(r[0])
 print(rd,'score',score,'nodes',total,'bad',len(extra),'peak',max(ex+[0]),'active',len(rhs),flush=True)
 if not extra or score<.00005:
   (D/'r26polys3.json').write_text(json.dumps(o,indent=2))
   break
 M=np.vstack([M]+extra);rhs=np.r_[rhs,np.zeros(len(extra))]
 z=linprog(-V,A_ub=csr_matrix(M),b_ub=rhs,bounds=(-4,4),method='highs-ipm',options={'time_limit':15.})
 if not z.success:raise RuntimeError(z.message)
 dump(z.x)

