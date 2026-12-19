"""Check optimal extension by five rows, with at most four excluded by Boolean affine geometry."""
from r22cert import prime,terms,prod,gcd,Counter,Fraction
from itertools import combinations
def verify():
    if not __debug__:raise RuntimeError('Do not use -O')
    N=23276
    G=prod(q for q in range(2,29) if prime(q) and N%q)
    assert G==440895
    rows={p:gcd(N-p,G) for p in range((N+2)//3,2*N//3+1) if prime(p)}
    core=Counter(t for t in rows.values() if t>1 and gcd(t,15)==1)
    extra=Counter(t for t in rows.values() if gcd(t,15)>1)
    def cols(t):return [i for i in terms(t) if i*i<=N]
    def cert(c,B,K,A):
        assert len(K)==len(A)
        assert sorted({d for t in c for d in cols(t)})==K
        w=dict(zip(K,A))
        y={t:B+sum(w[d] for d in cols(t)) for t in c}
        for d in K:
            assert sum(c[t]*y[t] for t in c if t%d==0)==0
        return Fraction(sum(c[t]*y[t]**2 for t in c),B*B)
    B=1585
    k=[7,13,17,19,91,119,133]
    a=[-1585,-1456,-1494,-1473,1456,1494,1473]
    w=dict(zip(k,a))
    v=cert(core,B,k,a)
    assert v==Fraction(2709,1585) and sum(core.values())==100
    assert len(extra)==26 and sum(extra.values())==521
    U=sorted({d for t in extra for d in cols(t) if d%3==0 or d%5==0})
    tab={}
    for t in extra:
        f=tuple(int(t%d==0) for d in U)
        assert f not in tab and (t%3==0)+(t%5==0)-(t%15==0)==1
        tab[f]=sum(w.get(d,0) for d in cols(t))
    sums={}
    worst=0
    count=0
    for f,g in combinations(tab,2):
        z=tuple(a+b for a,b in zip(f,g))
        s=tab[f]+tab[g]
        for y in sums.get(z,[]):
            worst=max(worst,abs(s-y))
            count+=1
        sums.setdefault(z,[]).append(s)
    upper=v+Fraction(worst**2,4*B*B)
    assert count==30 and worst==1494 and upper<2
    from itertools import combinations_with_replacement
    def solve(G,z):
        M=[[Fraction(t) for t in line]+[Fraction(q)] for line,q in zip(G,z)]
        for i in range(len(z)):
            assert M[i][i]
            M[i]=[v/M[i][i] for v in M[i]]
            for j in range(len(z)):
                if i!=j and M[j][i]:M[j]=[x-M[j][i]*y for x,y in zip(M[j],M[i])]
        return [line[-1] for line in M]
    G0=[[sum(m for t,m in core.items() if t%d==t%e==0) for d in k] for e in k]
    ID=lambda j:[int(j==i) for i in range(7)]
    inv=[solve(G0,ID(j)) for j in range(7)]
    patterns={t:[int(t%d==0) for d in U] for t in extra}
    def add(base,t,idx):
        row=patterns[t]+[int(i==idx) for i in range(5)]
        for i in range(len(U)):
            if not row[i]:continue
            if i not in base:
                return {**base,i:row},None
            b=base[i]
            row=[b[i]*r-row[i]*c for r,c in zip(row,b)]
        return base,row[-5:]
    vals={4:[],5:[]}
    def value(ts,relation,sizes):
        r=[sum(z for t,z in zip(ts,relation) if t%d==0) for d in k]
        cost=sum(Fraction(z*z,m) for z,m in zip(relation,sizes))
        extra_cost=sum(r[i]*r[j]*inv[i][j] for i in range(7) for j in range(7))
        return v+Fraction(sum(x*y for x,y in zip(a,r)),B)**2/(cost+extra_cost)
    tests=Counter()
    def search(prefix,remaining,base,rel):
        depth=len(prefix)
        if depth>=4:
            tests[depth]+=1
            if rel:
                val0=value(prefix,rel,[1]*depth)
                vals[depth].append((val0,prefix))
                if depth==4:
                    for i,t in enumerate(prefix):
                        if extra[t]>1:
                            vals[5].append((value(prefix,rel,[1+(i==j) for j in range(4)]),prefix+[t]))
        if depth==5:return
        for j,t in enumerate(remaining):
            new,rr=add(base,t,depth)
            assert not(rr and rel)
            search(prefix+[t],remaining[j+1:],new,rel or rr)
    search([],sorted(extra),{},None)
    assert tests=={4:14950,5:65780} and len(vals[4])==30
    assert max(vals[4])[0]==Fraction(25901739,13533263)
    for i in (4,5):
        top=max(vals[i]);print(i,len(vals[i]),top,float(top[0]),sum(vv>=2 for vv,_ in vals[i]))
    assert max(vals[5])[0]==Fraction(4729769,2240485)
    assert len(vals[5])==742 and sum(z>=2 for z,_ in vals[5])==5
    assert all(len(set(r))==5 for z,r in vals[5] if z>=2)
    print([(str(z),r) for z,r in vals[5] if z>=2])
    print('best primes',[min(p for p in rows if rows[p]==t) for t in max(vals[5])[1]])
    keys=[7951,8191,9421,10831,11971]
    assert [rows[p] for p in keys]==[5,35,85,95,11305]
    C=core+Counter(rows[p] for p in keys)
    assert sum(C.values())==105
    k=[5,7,13,17,19,35,85,91,95,119,133]
    a=[-15829655,-27249638,-25304576,-25561290,-25112103,9732470,8044122,25420289,7594935,23843397,22869051]
    val=cert(C,27507767,k,a)
    assert val==Fraction(57945123,27507767)>2
    print('23276: core',v,'at most four',upper,float(upper),'five',val,float(val))
if __name__=='__main__':verify()
