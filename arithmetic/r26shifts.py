"""Integer construction of label cover tables with disjoint channels."""
from pathlib import Path
import math,sys,json

def cover(X):
    assert X%2==0
    H=math.isqrt(X)*2
    N=4*X+2*H
    z=bytearray([1])*(N+1)
    z[0]=z[1]=0
    for i in range(2,math.isqrt(N)+1):
        if z[i]:z[i*i::i]=bytes(len(z[i*i::i]))
    allbits=(1<<(3*X//2))-1
    seq=int(''.join(str(t) for t in reversed(z[X+1:N:2])),2)
    sets={j:(seq>>j)&allbits for j in range(1,H+1)}
    out=[]
    for attempt in range(3):
        unseen=allbits
        D=[]
        while unseen and sets:
            j=max(sets,key=lambda j:(sets[j]&unseen).bit_count())
            hit=sets.pop(j)&unseen
            if not hit:break
            D.append(j)
            unseen^=hit
        if unseen:break
        out.append(D)
        assert all(any(z[n+2*j] for j in D) for n in range(X+1,4*X,2))
    assert len(out)>0
    return dict(X=X,H=H,D=out)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not use -O')
    a=[cover(X) for X in [4096,16384,65536]]
    path=Path(__file__).with_suffix('.json')
    if '--emit' in sys.argv:path.write_text(json.dumps(a,indent=1)+'\n',encoding='utf8')
    else:assert json.loads(path.read_bytes())==a
    print([(u['X'],u['H'],[(len(v),max(v)) for v in u['D']]) for u in a])

