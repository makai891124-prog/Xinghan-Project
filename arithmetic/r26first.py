"""Independent child-first enumeration; no external packages."""
from pathlib import Path
import math,sys,json
def test(X=1000000):
    if not __debug__:raise RuntimeError('No -O')
    # For x=3 to X locate its first father with q <= 10000.
    N=2*X+20000
    z=bytearray([1])*(N+1)
    z[0]=z[1]=0
    for i in range(2,math.isqrt(N)+1):
        if z[i]:z[i*i::i]=bytes(len(z[i*i::i]))
    ps=[a for a in range(3,N+1,2) if z[a]]
    equal=0;miss=[];count=0;maxq=[0];maxa=[0];later=0
    for x in range(3,X+1):
        n=x+x
        for q in ps:
            if q>10000:raise RuntimeError('increase first-prime cutoff')
            if z[n+q]:break
        if q>maxq[0]:maxq=[q,x]
        r=x+q
        if z[abs(n-q)] and abs(n-q)>=3:
            assert q<n
            equal+=1
            continue
        for a in ps:
            if a>r:
                miss.append([x,r])
                break
            if z[2*r-a] and z[abs(n-a)] and abs(n-a)>=3:
                assert a<n
                if a>maxa[0]:maxa=[a,x,q]
                if a>q:later+=1
                count+=1
                break
    assert equal+count+len(miss)==X-2
    return dict(X=X,same=equal,other=count,miss=miss,maxq=maxq,maxa=maxa,other_greater=later)
if __name__=='__main__':
    a=test()
    path=Path(__file__).with_suffix('.json')
    if '--emit' in sys.argv:path.write_text(json.dumps(a,indent=1)+'\n',encoding='utf8')
    else:assert json.loads(path.read_bytes())==a
    print(a)

