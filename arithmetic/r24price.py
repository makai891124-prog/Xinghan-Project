"""All prime rows, distinct visible primes and legal pairs. Only integer comparisons."""
from r22cert import P,Q,gcd,prod,Counter,terms,bisect_left,bisect_right,json,sys,D
from itertools import combinations
def run():
    if not __debug__:raise RuntimeError("Use normal Python, not -O")
    counts=Counter()
    first={}
    for n in range(22028,100001,4):
        primes=[q for q in Q if q**3<=n and n%q]
        G=prod(primes)
        row=P[bisect_left(P,(n+2)//3):bisect_right(P,2*n//3)]
        z=len(row)
        freq=Counter(gcd(n-p,G) for p in row)
        c=[0]*317
        for v,num in freq.items():
            for d in terms(v):
                if d*d<=n:c[d]+=num
        flags=set()
        def record(t,data):
            counts[t]+=1
            flags.add(t)
            if t not in first:first[t]=[n,z,*data]
        for p,q in combinations(primes,2):
            counts['comparisons']+=1
            if c[p]<=c[q]:record('tie' if c[p]==c[q] else 'reversed',[p,q,c[p],c[q]])
            if (p*q)**2<=n:
                counts['legal_pairs']+=1
                vals=[p,q,c[p],c[q],c[p*q]]
                if not c[p*q]:record('missing',vals)
                elif c[p]*c[q]==z*c[p*q]:record('independent',vals)
                elif c[p]*c[q]<z*c[p*q]:record('more',vals)
                else:record('less',vals)
            if c[p]>c[q]:
                for r in primes:
                    if r in (p,q) or (q*r)**2>n:continue
                    counts['contexts']+=1
                    if 0<c[p*r]<c[q*r]:record('flip',[p,q,r,c[p],c[q],c[r],c[p*r],c[q*r]])
        for t in flags:counts['centers_'+t]+=1
        counts['centers']+=1
        counts['rows']+=z
    assert counts['centers']==19494
    result={'counts':dict(sorted(counts.items())),'first':first}
    path=D/'r24price.json'
    if '--emit' in sys.argv:path.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    else:assert json.loads(path.read_bytes())==result
    print(json.dumps(result))
if __name__=='__main__':run()
