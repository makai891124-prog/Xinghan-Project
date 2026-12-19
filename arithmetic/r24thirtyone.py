"""Exact certificate. No scipy, floating point calculations or reliance on a solver."""
from r24eighteen import D,json,Counter,terms,Fraction,rows
def check():
    if not __debug__:raise RuntimeError("Use normal Python")
    n=23276
    c,_=rows(n)
    del c[1]
    labels=sorted(c)
    cols=sorted({d for t in labels for d in terms(t) if d*d<=n})
    assert cols==[3,5,7,13,15,17,19,21,35,39,51,57,65,85,91,95,105,119,133]
    def residual(b,coef):
        assert len(coef)==len(cols) and all(type(v)==int for v in coef)
        return [b+sum(v for d,v in zip(cols,coef) if t%d==0) for t in labels]
    r=residual(13,[-10,-10,-10,-10,6,-10,-10,4,7,6,8,4,4,4,6,4,-3,4,8])
    hi=[t for t,v in zip(labels,r) if abs(v)>3]
    low=[t for t,v in zip(labels,r) if abs(v)<3]
    assert len(low)==14 and all(abs(v)<=1 for v in r if abs(v)<3)
    assert hi==[221,247] and all(c[t]==1 for t in hi) and max(map(abs,r))==7
    assert 49+29*9<338 and 2*49+26*9+2*1<338
    stats=Counter()
    def tree(q,L,U):
        stats['nodes']+=1
        if q==0:
            assert sum(L)>30
            stats['empty']+=1
            return
        if len(q)==4:
            i,b,p,s=q
            assert 0<=i<len(labels) and L[i]<=b<U[i]
            u=U.copy();u[i]=b
            l=L.copy();l[i]=b+1
            tree(p,L,u);tree(s,l,U)
            return
        stats['witnesses']+=1
        a=10**6
        weights=[e*e for e in residual(a,q)]
        left=30-sum(L)
        assert left>=0
        cost=sum(x*y for x,y in zip(L,weights))
        for i in sorted(range(len(labels)),key=lambda i:-weights[i]):
            v=min(left,U[i]-L[i])
            left-=v
            cost+=v*weights[i]
        assert cost<2*a*a
        stats['max']=max(stats['max'],cost)
    data=json.loads((D/'r24tree30.json').read_bytes())
    assert len(data)==1+len(low)
    for t,q in zip([0]+low,data):
        L=[int(z in hi or z==t) for z in labels]
        U=[(int(z==t) if z in low else c[z]) for z in labels]
        tree(q,L,U)
    m={3:2,5:2,7:2,13:5,17:3,19:3,57:1,65:1,85:1,95:1,105:2,119:1,
       221:1,247:1,663:1,1365:1,1729:1,1785:1,1995:1}
    y=dict(zip(m,[2,3,2,6,4,4,-1,-1,-1,-1,-3,-1,-2,-2,-1,1,-1,1,1]))
    assert sum(m.values())==31 and all(c[t]>=a>0 for t,a in m.items())
    assert all(sum(w for t,w in y.items() if t%d==0)==0 for d in cols)
    val=sum(y.values())**2/sum(Fraction(w*w,m[t]) for t,w in y.items())
    assert sum(y.values())==10 and val>2
    print("23276 full dictionary: minimum 31 rows, upper witness",str(val),dict(stats))
if __name__=='__main__':check()
