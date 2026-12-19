"""Integer-only verifier of the 19,494 rough-row least-squares fits. Requires no third-party package."""
from r22cert import P,Q,terms,binary,check,prod,gcd,bisect_left,bisect_right,Counter,Fraction,D
import sys,json
def collect():
    if not __debug__:raise RuntimeError("never use -O")
    with (D/'r23rough.jsonl').open() as f:
        for n in range(22028,100001,4):
            k,r,w=json.loads(next(f))
            assert k==n
            g=prod(p for p in Q if p**3<=n)
            C=Counter(gcd(n-p,g) for p in P[bisect_left(P,(n+2)//3):bisect_right(P,2*n//3)] if gcd(n-p,30)==1)
            C.pop(1,None)
            assert r==sum(C.values()) and r>0
            rows=[(b,[j for j in terms(t) if j*j<=n]) for t,b in C.items()]
            cols=sorted({j for b,js in rows for j in js})
            assert all(sum(j%q==0 for q in Q) in (1,2) for j in cols)
            E=check(C,rows,cols,w)
            yield n,r,w,cols,rows,E
        assert f.read()==''
def verify():
    L=[]
    stats=Counter()
    ex={}
    def rec(name,n,v):
        for x,sg in [('min',1),('max',-1)]:
            key=name+'_'+x
            if key not in ex or sg*ex[key][1]>sg*v:ex[key]=n,v
    for n,r,w,cols,rows,E in collect():
        stats['centers']+=1
        stats['active']+=r
        stats['equations']+=len(cols)
        stats['mod2_full']+=int(binary(rows)==len(cols))
        stats['mod2_with_const_full']+=int(binary([(b,[1]+js) for b,js in rows])==len(cols)+1)
        stats['zeros']+=int(not E)
        stats['exact_two']+=int(E==2)
        stats['rank_loss']+=int(w[0]!=len(cols))
        stats['max_coeff_over_one']+=int(max(abs(i) for i in w[2:])>w[1])
        stats['without_pairs']+=int(all(j in Q for j in cols))
        rec('minimum_energy',n,E)
        rec('relative_energy',n,E/r)
        rec('coefficient',n,Fraction(max(abs(i) for i in w[2:]),w[1]))
        rec('columns',n,len(cols))
        if E<2:L.append([n,str(E)])
    print(dict(stats),len(L),L[:2],L[-2:])
    for k,(n,v) in ex.items():print(k,n,float(v))
    summary={'counts':dict(stats),'minmax':{k:[n,str(v)] for k,(n,v) in ex.items()},'below_two':L}
    path=D/'r23summary.json'
    if '--emit' in sys.argv:path.write_text(json.dumps(summary,indent=1)+'\n',encoding='ascii')
    else:assert json.loads(path.read_bytes())==summary
if __name__=='__main__':verify()
