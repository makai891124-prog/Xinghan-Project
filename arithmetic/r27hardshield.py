"""Regenerate small resilient tables. All results checked by direct trial against an integer sieve."""
from math import isqrt
from pathlib import Path
import json, sys

def sieve(n):
    p=bytearray([1])*(n+1)
    p[0]=p[1]=0
    for q in range(2,isqrt(n)+1):
        if p[q]:p[q*q::q]=bytes(len(p[q*q::q]))
    return p

def greedy(masks,n,m):
    full=(1<<n)-1
    lev=[full]+[0]*m
    result=[]
    while any(lev):
        def val(r):
            return sum((levels&r).bit_count()<<(m-i) for i,levels in enumerate(lev))
        a=max(masks,key=lambda t:val(masks[t]))
        r=masks.pop(a)
        assert val(r)>0
        for i in range(m,0,-1):
            lev[i]=(lev[i]&~r)|(lev[i-1]&r)
        lev[0]&=~r
        result.append(a)
    return result

def experiment(X,m):
    H=isqrt(48*X)
    p=sieve(12*X+2*H)
    z=int(''.join(map(str,reversed(p[1::2]))),2)
    # bit j at x=X/2+1+j uses odd-prime index x-(a+1)/2
    a0=X//2+1
    W=(1<<(X//2))-1
    A=greedy({a: (z>>(a0-(a+1)//2)) & W & (W<<max(0,a-a0)) for a in range(3,X+1,2) if p[a]},X//2,m)
    T=greedy({d:z>>d for d in range(1,H+1)},6*X,m)
    assert len(A)==len(set(A)) and len(T)==len(set(T))
    assert min(sum(p[n+2*d] for d in T) for n in range(1,12*X,2))>=m+1
    first_max=0; successful=0
    for x in range(a0,X+1):
        q=next(q for q in range(3,5*x+1,2) if p[q] and p[2*x+q])
        r=x+q
        assert r<=6*x
        first_max=max(first_max,q)
        hit=0
        for a in A:
            if a>x or not p[a] or not p[2*x-a]:continue
            hit+=1
            count=0
            for d in T:
                y=r+d-a
                if p[2*(r+d)-a]:
                    assert p[r+d-y] and p[r+d+y] and y+3<=r+d and r+d-y<=x
                    count+=1
            assert count>=m+1
            successful+=count
        assert hit>=m+1
    return dict(X=X,m=m,H=H,q_max=first_max,n_labels=len(A),n_shifts=len(T),witnesses=successful,A=A,T=T)

def clouds(X,K):
    p=sieve(2*X)
    Q=[q for q in range(3,K+1,2) if p[q]]
    P=[r for r in range(X+1,2*X,2) if p[r] and not any(p[r-2*K:r])]
    pairs=set();anchor=0
    for r in P:
        for q in Q:
            x=(r-q)//2
            assert p[r] and r-q==2*x and not any(p[2*x+t] for t in range(3,q,2) if p[t])
            assert x not in pairs
            pairs.add(x)
            assert not any(p[2*x-a] for a in range(3,K+1,2) if p[a])
            a=next(a for a in range(3,x+1,2) if p[a] and p[2*x-a])
            assert a>K
            anchor=max(anchor,a)
    return dict(X=X,K=K,primes=len(P),q=len(Q),blocked=len(pairs),max_first_label=anchor)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('No -O')
    path=Path(__file__).with_suffix('.json')
    obj=dict(tables=[experiment(X,m) for X in (2048,8192,32768) for m in (0,1,2)],clusters=[clouds(1000000,k) for k in (10,20,30)])
    if '--create' in sys.argv:path.write_text(json.dumps(obj,indent=1)+'\n',encoding='utf8')
    else:assert json.loads(path.read_bytes())==obj
    print([(v['X'],v['m'],v['n_labels'],v['n_shifts'],v['witnesses']) for v in obj['tables']])
    print(obj['clusters'])
