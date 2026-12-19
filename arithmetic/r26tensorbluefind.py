from r26bluefind import high,hidden,N,U,certify
import json
import sympy as sp
from pathlib import Path
m=10
boxes=[[int(x) for x in sp.primerange(start,start+300)][:m] for start in [455,997,2081,4253,4600]]
print(boxes,flush=True)
A,B,C,D,E=boxes
G=[]
for i,j,k,shift in [(A,B,C,0),(A,B,E,0),(A,C,D,0),(A,C,E,0),(A,D,E,-1)]:
    for u,x in enumerate(i):
        for v,y in enumerate(j):
            z=k[(u+v+shift)%m]
            G+=hidden((x,y,z),1)
print(len(G),flush=True)
for i,j in [(A,C),(A,D),(A,E),(B,E),(C,E),(D,E)]:
    for a in i:
        for b in j:
            G+=hidden((a,b),1)
print(len(G),flush=True)
used=set()
for i,j in [(A,B),(B,C),(C,D)]:
    for a in i:
        for b in j:
            G+=high(a,b,1,used)
    print(len(G),flush=True)
v=certify([G],N,U)
v['boxes']=boxes
Path(__file__).with_name('r26tensorblue.json').write_text(json.dumps(v,separators=(',',':'))+'\n',encoding='ascii')
print(len(v['proofs']))
