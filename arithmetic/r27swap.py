"""Keep all projected counts and the extra-axis histogram, change the paired slots."""
from r27cube import faces,cols,path,U,N,H,verify
from pathlib import Path
from collections import Counter
from math import gcd,prod
from itertools import product
import sys,json
swap=Path(__file__).with_suffix('.json')
def mate(S):
    return S+(H,) if all(set(S)&set(a) for a in U[2:]) else S
def create():
    from r25find import certify
    from sympy import nextprime,isprime
    groups=[]
    for S,T in faces():
        if T==mate(S):continue
        M=mate(S);a=prod(M)
        y=max(N//(3*a),200000)
        group=[]
        while len(group)<9:
            y=int(nextprime(y))
            assert 3*a*y<2*N
            if isprime(N-a*y):group.append((*M,y))
        groups.append(group)
    swap.write_text(json.dumps(certify(groups,N,200000),separators=(',',':')),'utf8')
def check():
    verify()
    X=json.loads(path.read_bytes());Y=json.loads(swap.read_bytes())
    assert Y['N']==N and Y['U']**3==N and len(Y['groups'])==40
    pp={2}
    for p in sorted(map(int,Y['proofs'])):
        a,fac=Y['proofs'][str(p)]
        assert 1<a<p and all(int(q) in pp and 0<e<p for q,e in fac.items())
        assert prod(int(q)**e for q,e in fac.items())==p-1
        assert pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//int(q),p)-1,p)==1 for q in fac)
        pp.add(p)
    pairs={tuple(sorted((a,b,H))) for a,b in product(*U[:2])}
    assert len(pairs)==4 and all(prod(k)**2<=N for k in pairs)
    old={N-prod(r) for g in X['groups'] for r in g}
    new=set(); extra=iter(Y['groups']);hist1=Counter();hist2=Counter()
    weights={():1}
    for S,_ in faces():
        if len(S)<4:weights[S]=(-1)**len(S)
    for k in pairs:weights[k]=1
    assert all(prod(k)**2<=N and len(set(k))==len(k) for k in weights)
    # Match optimum on the first design, set its 360 new neighbours to zero.
    fit={():65}
    for S,T in sorted(faces(),key=lambda row:len(row[0])):
        a,b,c,d=(int(bool(set(S)&set(g))) for g in U)
        # 65 times the conditional 97-response, with no term containing c*d
        value=4-6*(a+b)+4*a*b+6*a*b*(c+d)
        if len(S)<4:
            fit[S]=(-1)**(len(S)+1)*(16//(2**len(S)))-value*a*b-sum(fit.get(k,0) for k in cols(S))
        key=tuple(sorted(S+(H,)))
        if prod(key)**2<=N:
            fit[key]=value-sum(fit.get(k,0) for k in cols(key) if H in k)-4
    fit[(H,)]=4
    assert all(prod(k)**2<=N and len(set(k))==len(k) for k in fit)
    union65={}
    for (S,T),g in zip(faces(),X['groups'],strict=True):
        M=mate(S)
        rows=g if M==T else next(extra)
        for r in g:
            val=sum(fit.get(k,0) for k in cols(T))
            assert val==(-1)**(len(S)+1)*(16//(2**len(S)))
            union65[N-prod(r)]=val
        assert len(rows)==9
        hist1[(len(S),H in T)]+=len(g)
        hist2[(len(S),H in M)]+=len(rows)
        for row in rows:
            p=N-prod(row)
            if M!=T:
                assert p in pp and set(row)<=pp and p not in old
            assert N<3*p<2*N and p not in new and len(set(row))==len(row)
            assert tuple(row[:-1])==M and max(M)**3<=N<row[-1]**3
            assert sum(weights.get(k,0) for k in cols(M))==0
            zz=sum(fit.get(k,0) for k in cols(M))
            if M!=T:assert zz==0
            union65[p]=zz
            new.add(p)
    assert hist1==hist2 and next(extra,None)==None
    assert len(old)==len(new)==720 and len(old&new)==360
    assert len(union65)==1080 and sum(v*v for v in union65.values())==144*65
    print("union optimum 144/65, axis swap: 1080 distinct, 360 shared, 720 per design; optima 144/65 versus 0", sorted(hist2.items()))
if __name__=='__main__':
    if '--create' in sys.argv:create()
    check()

