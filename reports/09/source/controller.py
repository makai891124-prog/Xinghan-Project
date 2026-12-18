"""Two binary, synchronous finite-state realizations. Python 3.10+, no dependencies.
A tick reads the old register, a direction, and a five-bit joint target residue.
The register is the only persistent state. ROM geometry is specified in sections 40–41.
Run without arguments to verify the supplied contents, or use --write to regenerate.
"""
from itertools import product
from pathlib import Path
import sys
root=Path(__file__).resolve().parent
sign=(-1,1)
# First four states admit an expensive predecessor. Last two use the small bank.
Q=[(-1,None),(1,None),(-1,-1),(1,1),(-1,1),(1,-1)]
def compress(a,b,c):
    return Q.index((c,None if b==c else a))
def guess(i):
    c,z=Q[i]
    return -c if z is None else -c*z
def successor(i,d):
    c,z=Q[i]
    b=c if z is None else -c
    return compress(b,c,d)
def tables(grid):
    P,B,width=(5,5,5) if grid=='J' else (7,3,6)
    pre=[0,P,2*P,3*P,4*P,4*P+B]
    cap=[P]*4+[B]*2
    # read bank: high three bits Q, then prediction bit, then three bits j
    read=[0]*(2**width)
    for q in range(6):
        for j in range(cap[q]):
            read[pre[q]+j]=(q<<4)|((guess(q)>0)<<3)|j
    # update bank: qqq d zzzzz. z=5*i+j in square or z=3*i+j in triangle.
    update=[0]*512
    for q,d,z in product(range(6),sign,range(P*B)):
        new=successor(q,d)
        j=z%B if guess(q)==d else z//B
        assert 0<=j<cap[new]
        update[(q<<6)|((d>0)<<5)|z]=pre[new]+j
    return width,pre,read,update
def rom(grid,typ,data,b):
    path=root/(grid+'-'+typ+'.txt')
    text=''.join(format(x,'0%db'%b)+'\n' for x in data)
    if '--write' in sys.argv:path.write_bytes(text.encode('ascii'))
    assert text==path.read_text(encoding='ascii')
    return [int(w,2) for w in path.read_text(encoding='ascii').splitlines()]
def tick(read,update,address,d,z):
    q=read[address]>>4
    return update[(q<<6)|((d>0)<<5)|z]
def inspect(grid):
    b,base,read,update=tables(grid)
    read=rom(grid,'read',read,7)
    update=rom(grid,'write',update,b)
    P,B=(5,5) if grid=='J' else (7,3)
    reached=set()
    for a,b0,c,d in product(sign,repeat=4):
        q=compress(a,b0,c)
        for z in range(P*B):
            # independent CRT witness: all z arise from a lattice target
            assert any(((x-2*y)%P)*B+(x+2*y)%B==z for x in range(P) for y in range(P))
            for i in range(base[q],base[q]+(P if q<4 else B)):
                out=read[i]
                oldguess=1 if (out>>3)&1 else -1
                if b0!=c:assert oldguess==a*b0
                nxt=tick(read,update,i,d,z)
                reached.add(nxt)
                newq,j=read[nxt]>>4,read[nxt]&7
                assert newq==compress(b0,c,d)
                assert j==(z%B if oldguess==d else z//B)
                if c!=d:assert (1 if (read[nxt]>>3)&1 else -1)==b0*c
    assert reached==set(range(4*P+2*B))
    assert all(0<=x<2**b for x in update)
    if grid=='H':
        z=((3-2*2)%7)*3+(3+2*2)%3
        assert (base[compress(1,1,-1)],z,tick(read,update,base[4],-1,z))==(28,19,6)
    print(grid,'live bits',b,'reachable',len(reached),'ROM bits',7*len(read)+b*len(update))
if __name__=='__main__':
    for grid in ('J','H'):inspect(grid)
    print('PASS all reachable register updates, predictions, and residue pairs.')

