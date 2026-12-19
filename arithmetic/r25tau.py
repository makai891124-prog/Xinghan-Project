"""Integer minimum row deletion in the prime-pair graph. No optimizer."""
from r24eighteen import rows,rel,Counter,D,json,sys

def minimum(c,g):
    base=sum(c[a*b] for a,b in g)
    deg=Counter()
    for a,b in g:
        deg[a]+=c[a*b]
        deg[b]+=c[a*b]
    # Removing a vertex costs its singletons. Savings over removing all
    # edges = sum(deg-m) on deleted vertices minus deleted internal edges.
    l=sorted([p for p in deg if deg[p]>c[p]],key=lambda p:c[p]-deg[p])
    def save(i,s):
        if i==len(l):return 0
        p=l[i]
        d=deg[p]-c[p]-sum(c[p*q] for q in s if (min(p,q),max(p,q)) in g)
        v=save(i+1,s)
        return max(v,d+save(i+1,s+[p])) if d>0 else v
    return base-save(0,[]),len(l)

def test():
    if not __debug__:raise RuntimeError("Do not optimize Python")
    freq=Counter()
    small=[]
    largest=0
    for n in range(22028,100001,4):
        c,q=rows(n)
        g=set(rel(n,c,q))
        t,k=minimum(c,g)
        largest=max(k,largest)
        if t<=7:small.append([n,t])
        freq[t]+=1
        if n<24000 or k>=9 and n%68==0:
            from itertools import combinations
            l=sorted(set(v for e in g for v in e))
            assert min(sum(c[p] for p in l if p not in S)+sum(c[p*q] for p,q in combinations(S,2) if (p,q) in g) for i in range(len(l)+1) for S in combinations(l,i))==t
    out=json.loads(json.dumps(dict(histogram=sorted(freq.items()),small=small,largest=largest)))
    print('tau',sum(freq.values()),len(small),largest,sorted(freq.items())[:10],small[:6])
    path=D/'r25tau.json'
    if '--emit' in sys.argv:path.write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    else:assert json.loads(path.read_bytes())==out
if __name__=='__main__':test()
