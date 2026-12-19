"""Exact eight-row test for the central prime window."""
from r24eighteen import rows,Counter,json,D,Fraction,sys
from r22cert import P
from itertools import combinations
def test():
    if not __debug__:raise RuntimeError('Use normal Python')
    histogram=Counter()
    singles=Counter()
    first={}
    mx=-1
    degreechecked=0
    covered=[0]*3
    pivots=[]
    prime=set(P)
    for n in range(22028,100001,4):
        c,q=rows(n)
        triples=[]
        for a,b,d in combinations(q,3):
            t=a*b*d
            if (a*b)**2<=n or not c[t]:continue
            assert c[t]==1 and n-t in prime and n<=3*t<=2*n
            assert (3*a)**3>=n
            triples.append((a,b,d))
        histogram[len(triples)]+=1
        if len(triples)>mx:mx=len(triples);peak=[n,triples]
        ok=[]
        for v,u in combinations(triples,2):
            slots=Counter(v+u)
            if any(c[p]<k for p,k in slots.items()):continue
            ok.append(len(set(v)&set(u)))
            degreechecked+=1
            if len(ok)==1:
                pivots.append([n,v,u])
                first.setdefault('eight',[n,v,u,[(p,c[p]) for p in slots]])
        for j in set(ok):covered[j]+=1
        if not ok and len(triples)>=2:
            singles['short']+=1
            first.setdefault('short',[n,triples,[(p,c[p]) for p in q]])
        if len(triples)==1:first.setdefault('one',[n,triples])
        if n==23276:first['23276']=[n,triples]
    out=dict(histogram=sorted(histogram.items()),first=first,peak=peak,
      short=singles['short'],centers=len(pivots),pairs=degreechecked,by_shared_axes=covered)
    o=json.loads(json.dumps(out))
    print(json.dumps(o)[:1430])
    path=D/'r25eight.json'
    if '--emit' in sys.argv:path.write_text(json.dumps(o,indent=2)+'\n',encoding='utf8')
    else:assert o==json.loads(path.read_bytes())
if __name__=='__main__':test()
