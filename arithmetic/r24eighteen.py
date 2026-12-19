from r22cert import P,Q,gcd,prod,Counter,terms,bisect_left,bisect_right,json,sys,D
from itertools import combinations
from fractions import Fraction
def rows(n):
    primes=[q for q in Q if q**3<=n and n%q]
    G=prod(primes)
    row=P[bisect_left(P,(n+2)//3):bisect_right(P,2*n//3)]
    freq=Counter(gcd(n-p,G) for p in row)
    return freq,primes
def rel(n,c,qs):
    return [(p,q) for p,q in combinations(qs,2) if (p*q)**2>n and c[p*q] and c[p] and c[q]]

def edges(c,r,k):
    def visit(i,b,u):
        if not b:
            yield tuple(u)
        elif i<len(r):
            p,q=r[i]
            for v in range(min(b,c[p*q]),-1,-1):
                yield from visit(i+1,b-v,u+[(p,q)]*v)
    yield from visit(0,k,[])
def trial(c,e,total):
    d=Counter(p for pair in e for p in pair)
    a={p:1 for p in d}
    left=total-len(a)-len(e)
    if left<0:return
    for i in range(left):
        choices=[p for p in d if a[p]<c[p]]
        if not choices:return
        p=max(choices,key=lambda p:Fraction(d[p]**2,a[p]*(1+a[p])))
        a[p]+=1
    val=len(e)**2/(len(e)+sum(Fraction(d[p]**2,a[p]) for p in d))
    if val>=2:return [e,a,str(val)]
def find(c,r):
    k=sum(c[p*q] for p,q in r)
    for total in range(18,28):
        for j in range(min(6,k),2,-1):
            if (total-j)*(j-2)<8*j:continue
            for e in edges(c,r,j):
                cert=trial(c,e,total)
                if cert:return [total,j,cert]

def test():
    if not __debug__:raise RuntimeError("Use normal Python")
    counts=Counter();rare={}
    for n in range(22028,100001,4):
        c,q=rows(n)
        r=rel(n,c,q)
        assert all(c[p] for p in q)
        cap=sum(c[p*q] for p,q in r)
        if cap<=2:
            assert n==23276 and cap==2
            counts['impossible']+=1
            continue
        goal={3:27,4:20,5:19}.get(cap,18)
        k=min(6,cap)
        if k==6:
            d=Counter()
            pairs=[]
            for p,q in r:
                v=min(c[p*q],c[p]-d[p],c[q]-d[q],6-len(pairs))
                if v:
                    pairs+=[(p,q)]*v
                    d[p]+=v
                    d[q]+=v
                if len(pairs)==6:break
            if len(pairs)==6:
                cert=[18,6,[pairs,dict(d),'2']]
            else:cert=find(c,r)
        else:cert=find(c,r)
        total,j,(e,a,val)=cert
        assert total==goal and j==k and len(e)==k
        assert all(0<v<=c[p] for p,v in a.items())
        de=Counter(p for uv in e for p in uv)
        for (p,q),num in Counter(e).items():
            assert p<q and (p*q)**2>n and 0<num<=c[p*q]
        assert sum(a.values())+k==total
        assert k*k>=2*(k+sum(Fraction(t*t,a[p]) for p,t in de.items()))
        assert all((u-2)*(total-1-u)<8*u for u in range(3,min(cap,total-1)+1))
        counts[str(total)]+=1
        if k<6:rare[str(n)]=cert
    assert sum(counts.values())==19494
    result=json.loads(json.dumps(dict(counts=dict(counts),rare=rare)))
    path=D/'r24eighteen.json'
    if '--emit' in sys.argv:path.write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
    else:assert json.loads(path.read_bytes())==result
    print('exact single and over-budget pair minima',dict(counts))
if __name__=='__main__':test()

