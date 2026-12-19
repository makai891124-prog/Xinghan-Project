"""Independent integer audit for the partial result. No server interactions."""
from fractions import Fraction
from math import gcd
from pathlib import Path
import re
source = Path(__file__).with_name("CentralBand.lean").read_text(encoding="utf8")
assert "theorem exact_reduction" in source
J = [13,15,19,20,21,29,31,34,38,40,41,51,69]
B = [(0,1,0),(409,5,1),(2916,193,161),(5346,5,1),
     (5832,193,161),(6156,7,6),(6516,41,7)]
dens = sum(Fraction(1,6561*d) for b,d,e in B)
print("Residual before digit tests:",dens)
print("Residual after digit tests:",dens/3**len(J))
pairs = [(int(k),int(t)) for k,t in re.findall(r"\(exclude a (\d+) (\d+) ",source)]
for j in J:
    k = 3**j+2
    for q,t in pairs:
        if k % q: continue
        assert pow(64,t,q)==1
        assert gcd(pow(q-2,t,q)-1,q)==1
        k//=q
    assert k==1
print("Modular certificates:",len(pairs))
def witness(a,lo,hi):
    digits=pow(64,a,3**(hi+1))
    for j in range(lo,hi+1):
        k=3**j+2
        if digits//3**j%3 and gcd(pow(64,a,k)+2,k)==1:return j,k
    return None
covered=[6561*t+b for t in range(1024) for b,d,e in B if (6561*t+b)%d==e and 6561*t+b>0]
assert all(witness(a,10,18) is not None for a in covered)
print("Finite checks:",len(covered), "maximal index", max(witness(a,10,18)[0] for a in covered))
M=3**70
pows=[3**j for j in J]
def first():
    steps=[pow(64,6561*d,M) for _,d,_ in B]
    vals=[pow(64,b+6561*(1024+(e-6561*1024-b)*pow(6561,-1,d)%d),M) for b,d,e in B]
    for t in range(1024,5000000):
        for l,(b,d,e) in enumerate(B):
            a=6561*t+b
            if a%d!=e:continue
            m=vals[l]
            if all(m//p%3==0 for p in pows):
                assert m==pow(64,a,M)
                return a
            vals[l]=m*steps[l]%M
a=first()
if a is not None:
    print("First residual in scan (a,r) and candidate (j,k):",a,6*a,witness(a,2,69))
else: print("No residual in the search interval")
