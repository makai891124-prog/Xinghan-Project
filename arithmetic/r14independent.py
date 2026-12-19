from math import isqrt
from fractions import Fraction as Q
from sympy import primerange,factorint,divisors
import json,sys
from pathlib import Path
from collections import defaultdict
if not __debug__: raise RuntimeError("Use without -O")
cases=json.loads(Path(__file__).with_name("r14measure.json").read_bytes())
for a in cases[:3]:
 n=a["N"];counts=defaultdict(lambda:[Q(),Q(),Q()])
 for p in primerange((n+2)//3,2*n//3+1):
  r=factorint(n-p)
  t=sum(r.values())-len(r)
  d=1
  for q in r:
   if q**3<=n:d*=q
  if d==1:continue
  for i,z in enumerate([Q(0),Q(1,2),Q(1)]):counts[d][i]+=z**t
 for i,r in enumerate(a['histograms']):
  peak=Q(*r['peak'])
  for d,c in counts.items():
   if c[i]>peak:assert sum(Q(*r['weight'].get(str(k),[0,1])) for k in divisors(d) if k*k<=n)==0
  v=defaultdict(int)
  h=0
  for d,x in r['dual'].items():
   assert counts[int(d)][i]>=peak
   h+=x*x/counts[int(d)][i]
   for k in divisors(int(d)):
    if k*k<=n:v[k]+=x
  assert {k:x for k,x in v.items() if x}=={1:r['mass']}
  assert r['mass']**2/h==Q(*r['floor'])
 print(n,len(counts),'ok',flush=True)