"""Independent short checks, two constructive controls and weighted counts."""
import argparse,json
from collections import Counter
from itertools import product,combinations_with_replacement
from math import comb
from random import Random
from check_moments import raw,section,cleared
from check_residue import HERE
from segment import (ABC,SHORT,A,B,C,D,parse,cuts,key,after,decode,matrix,fixed,single,
                     difference,pin,quota,order,both,addresses,reorder_physical,choices,count_quota)
from wheel import film,check,read,columns,trace_power,totals,routes,parts


def direct(w):
    """Expand each rung by its binomial coefficients, with no translation formula."""
    mat=0
    for i in range(3):
        u=i
        for d,r in w:
            a=2-u-d
            if (a<0 or a>1+r or 1+r-a>2 or not comb(1+r,a)%2):
                break
            u=1+r-a
        else:
            mat+=1<<(3*i+u)
    return mat


def fingerprint():
    basis=list(map(parse,SHORT))
    for i,w in enumerate(basis):
        check(key(w)==i and matrix(i)==direct(w),"code")
    k=0
    for i,j in product(range(16),repeat=2):
        a,b=basis[i],basis[j]
        check(after(i,j)==key(a+b)and matrix(after(i,j))==direct(a+b),"product")
        if i<j:
            t=difference(a,b)
            check(len(t)==2 and single(a+t)!=single(b+t),"two-site experiment")
            k+=1
    for a,b,c in product(range(16),repeat=3):
        check(after(after(a,b),c)==after(a,after(b,c)),"associativity")
    cells=0
    for u in range(512):
        w=[pin(i,j)for i,j in product(range(3),repeat=2)if u>>(3*i+j)&1]
        for i,j in product(range(3),repeat=2):
            bit=sum(single(v+pin(j,i))for v in w)%2
            check(bit==u>>(3*i+j)&1,"recovered bit")
            cells+=1
    for n in (2,3,7,91):
        examples=["AI","AA","AD","DA","AB","BD","AC","BB","AE","DD","AG","BC","AF","BG","BF"]
        padded=[parse(x+("D" if x=="D"else"B")*(n-2)+y)for x,y in examples]
        check([key(s)for s in padded]==[i for i in range(16)if i!=11],"length padding")
    for n in (3,4,15,92):
        examples=["ACD","BBD","ABC","BBB","AAF","DDD","ABG"]
        for d,s in enumerate(examples):
            t=parse(s[0]+("D" if s[0]=="D"else"B")*(n-3)+s[1:])
            check(decode(key(t))[1]==d and sum(a+b for a,b in t)==n,"balanced")
    words=0
    for n in range(5):
        for w in product(ABC,repeat=n):
            check(matrix(key(w))==direct(w),"open path")
            words+=1
    a,b=parse("BC"),parse("AF")
    check(all(single(a+(x,))==single(b+(x,))for x in ABC)and
          single(a+parse("AD"))!=single(b+parse("AD")),"one or two")
    a,b=parse("ACD"),parse("ADC")
    check(list(cuts(a))==[(-1,6),(0,3),(0,5)]and not single(a)and single(b),"triangle")
    return dict(product=256,distinctions=k,associative=4096,formal=cells,words=words)


def partitions(n,total,cap):
    if n==0:
        if total==0:
            yield ()
        return
    for a in range(max(0,total-cap*(n-1)),min(cap,total)+1):
        for u in partitions(n-1,total-a,cap):
            yield (a,)+u


def all_short(n):
    """One physical inventory per distinct dot multiset. Clear denominators for
    all distinct column signatures, identifying only the two equal rail labels.
    """
    labels=columns(n)
    raw_terms=raw(section(film(n),film(n)))
    check(all(all(c[x]==c[y]for c,w in raw_terms)for x,y,z in labels),"rails")
    cache={}
    win=Counter()
    swappable=set()
    all_bags=set()
    physical=0
    for dots in combinations_with_replacement(range(3*n),n):
        w=tuple((d,q-1)for d,q in parts(n,dots))
        if w not in cache:
            cache[w]=cleared(raw_terms,dots)
            check(matrix(key(w))==direct(w),"binomial")
            check(fixed(key(w))==len(routes(n,dots))and single(w)==cache[w],"original foam")
        p=tuple(d+r for d,r in w)
        win[p]+=cache[w]
        k=tuple(sorted(w))
        if cache[w]:
            swappable.add(k)
        all_bags.add(k)
        physical+=1
    for w in all_bags:
        proposal=order(w)
        check((proposal is not None)==(w in swappable),"inventory criterion")
        if proposal is not None:
            check(Counter(proposal)==Counter(w)and cache[proposal]==1,"swapped")
    sorted_p={tuple(sorted(p)) for p,z in win.items()if z}
    for p,z in win.items():
        v=both(p)
        check((v is not None)==(tuple(sorted(p))in sorted_p),"both")
        if v is not None:
            u,w=v
            check(tuple(d+r for d,r in u)==p and Counter(u)==Counter(w)and cache[w]==1,"two moves")
        proposal=quota(p)
        check(z==count_quota(p)and bool(z)==(proposal is not None),"quota criterion")
        if proposal is not None:
            check(tuple(x+y for x,y in proposal)==p and cache[proposal]==1 and
                  len(set(addresses(proposal)))==n,"within columns")
    check(sum(win.values())==totals(n)["one"],"weighted")
    return dict(size=n,physical=physical,cleared=len(cache),quotas=len(win),
                can_adjust=sum(bool(z)for z in win.values()),bags=len(all_bags),
                can_order=len(swappable))


def many_quotas(n):
    found=0
    tested=0
    for p in partitions(n,n,3):
        v=quota(p)
        tested+=1
        u,j=both(p)
        check(Counter(u)==Counter(j)and tuple(d+r for d,r in u)==p and
              direct(j).bit_count()==1 and len(set(addresses(j)))==n,"long combined")
        if v is not None:
            check(tuple(d+r for d,r in v)==p and direct(v).bit_count()==1,"long quota")
            found+=1
    expected=trace_power([[1,1,1],[1,1,1],[0,1,1]],n)-2**n
    check(found==expected,"count of quotas")
    check(choices([{v:v[0]+1 for v in ABC}]*n)==totals(n)["one"],"full weights")
    return dict(size=n,cap_three=tested,can_adjust=found)


def many_bags(limit):
    n=0
    split=0
    rng=Random(129)
    for b,c,d,e,f,g,h in product(*(range(limit//i+1)for i in (1,2,1,2,3,2,3))):
        a=c+e+g+2*(f+h)
        m=a+b+c+d+e+f+g+h
        if not 3<=m<=limit:
            continue
        w=tuple(x for x,t in zip(ABC,(a,b,c,d,e,f,g,h))for _ in range(t))
        n+=1
        v=order(w)
        if b==m or d==m:
            check(v is None and not single(w),"constant")
            continue
        check(Counter(v)==Counter(w) and single(v)and direct(v).bit_count()==1,"bag")
        p=[(rng.randrange(x+1),x,y)for x,y in w]
        t=[(u,x-u,y)for u,x,y in p]
        rng.shuffle(t)
        changed=reorder_physical(t)
        check(Counter(changed)==Counter(t),"exact split")
        dots=tuple(i for Q,col in zip(changed,columns(m))for c,i in zip(Q,col)for _ in range(c))
        check(read(m,dots)==1,"physical rearrangement")
        split+=1
    return dict(through=limit,admissible=n,reordered=split)


def custom():
    rng=Random(54)
    for j in range(128):
        n=rng.randrange(3,8)
        sites=[{q:rng.randrange(1,7)for q in rng.sample(ABC,3)}for _ in range(n)]
        observed=0
        for w in product(*sites):
            if not single(w):
                continue
            m=1
            for q,d in zip(w,sites):
                m*=d[q]
            observed+=m
        check(observed==choices(sites),"local price")
    return 128


def audit():
    return dict(algebra=fingerprint(),short=[all_short(n)for n in range(3,7)],
                quotas=[many_quotas(n)for n in range(3,11)],bags=many_bags(15),custom=custom())


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    data=audit()
    path=HERE/"segment.json"
    if args.write:
        path.write_bytes((json.dumps(data,indent=2)+"\n").encode())
    check(data==json.loads(path.read_bytes()),"snapshot")
    print("PASS",data["bags"],sum(t["physical"]for t in data["short"]),"physical tables")
