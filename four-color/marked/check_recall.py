"""Checks from uncompressed routes, actual triangles, and exhaustive small partitions."""
from itertools import product,combinations,accumulate
from random import Random

from foam import check
from check_latitude import verify_rows
from latitude import turn,compile_plan
import recall as R


def execute(n,w):
    x,h = 0,(0,0)
    for b in w:
        x = (x-b)%n
        h = turn(h,b)
    return x,h


def active(n,w):
    x,h = execute(n,w)
    turns,observations = [],[]

    def ask():
        yes = (x,h)==(0,(0,0))
        observations.append(yes)
        return yes

    def move(b):
        nonlocal x,h
        turns.append(b)
        x = (x-b)%n
        h = turn(h,b)

    value = R.identify(n,ask,move)
    return value,turns,observations


def check_active(n):
    samples = [R.sample(n,j) for j in range(4*n)]
    check(len({execute(n,w) for w in samples})==4*n,'coverage')
    signatures = set()
    rows = 0
    for i,w in enumerate(samples):
        code,t,y = active(n,w)
        check(code==i==R.address(n,R.frame(n,w)),'address')
        check(len(y)==min(i+1,4*n-1)==len(t)+1,'timing')
        check(y==[False]*len(t)+[i<4*n-1],'first hit')
        signatures.add(tuple(y))
        for steps in {0,len(t)//2,len(t)}:
            u = w+tuple(t[:steps])
            verify_rows(n,len(u)+1,0,u)
            p,q = compile_plan(n,0,u)
            last = n*len(u)
            x,(a,b) = execute(n,u)
            check((p[last+x],q[last+x],q[last+(x+1)%n])==
                  (1-len(u)%2,a,1-b),'last row')
            rows += 1
    check(len(signatures)==4*n,'history transcripts')
    shortest = {}
    for u,v in combinations(samples,2):
        t = R.distinguish(n,R.frame(n,u),R.frame(n,v))
        def home(w):
            return execute(n,w)==(0,(0,0))
        check(t is not None and home(u+t)!=home(v+t),'valid separator')
        shortest[u,v] = len(t)
        if len(t)==n+1:
            for k in range(n+1):
                for b in product((0,1),repeat=k):
                    check(home(u+b)==home(v+b),'no earlier separation')
    check(max(shortest.values())==n+1 and min(shortest.values())==0,'horizon')
    print('scan',n,len(samples),'pairs',len(shortest),'deadline',max(shortest.values()),
          'actual tables',rows)


def schedules(k):
    if not k:
        yield ()
        return
    for x in product((0,1),repeat=k-1):
        pos = [0]+[i+1 for i,b in enumerate(x) if b]+[k]
        yield tuple(j-i for i,j in zip(pos,pos[1:]))


def check_save(n,end):
    rows = classes = partitions = 0
    for k in range(end+1):
        histories = {w:[execute(n,w[:i]) for i in range(k+1)]
                     for w in product((0,1),repeat=k)}
        for gaps in schedules(k):
            partitions += 1
            fit = {}
            sizes = R.count(n,gaps)
            for w,past in histories.items():
                sig = tuple(past[t] for t in accumulate(gaps))
                c = R.pack(n,gaps,w)
                check(0<=c<sizes and fit.setdefault(sig,c)==c,'unique compressed key')
                rows += 1
            check(len(fit)==sizes==len(set(fit.values())),'minimum for every partition')
            for sig,c in fit.items():
                v = R.representative(n,gaps,c)
                check(R.pack(n,gaps,v)==c and len(v)==k,'every label used')
                check(tuple(execute(n,v[:i]) for i in accumulate(gaps))==sig,'replay witness')
                check(tuple(R.restore(n,gaps,c))==
                      tuple(R.frame(n,v[:i]) for i in accumulate(gaps)),'prefix readout')
                classes += 1
    print('archive',n,'schedules',partitions,'inputs',rows,'classes',classes)


def check_room():
    trials = readings = maps = 0
    for n in (3,5,7,9):
        for k in (0,1,4,2*n-1,2*n,2*n+1,19,20):
            bound = min(2*n,k+1)
            enough = []
            histories = [(0,)*(k-i)+(1,)*i for i in range(bound)]
            old = [execute(n,w) for w in histories]
            seen = set()
            for left in range(n+3):
                # Enumerate every continuation to this depth from the original bit operations.
                for w in product((0,1),repeat=left):
                    x,u = execute(n,w)
                    # Implied inverse read directly as a physical column and orientation.
                    inv = (-x%n, (u[1],u[0]))
                    if inv in old:
                        seen.add(old.index(inv))
                    trials += 1
                live,m = R.room(n,k,left)
                check(set(live)==seen and m==len(seen)+int(len(seen)<bound),'future set')
                if m==bound:
                    enough.append(left)
                if n==5 and k in (19,20):
                    maps += 1
                    signatures = set()
                    for w in histories:
                        sig = []
                        for j in range(left+1):
                            for future in product((0,1),repeat=j):
                                full = w+future+(0,)*(left-j)
                                i = (k+j)*n
                                p,q = compile_plan(n,0,full,(1,1))
                                lamp = p[i]!=((k+j)%2) and q[i]==1 and q[i+1]==0
                                check(lamp==(execute(n,w+future)==(0,(0,0))),'padded lamp')
                                sig.append(lamp)
                                readings += 1
                        signatures.add(tuple(sig))
                        verify_rows(n,k+left+1,0,w+(0,)*left)
                    check(len(signatures)==m,'actual finite predictions')
            if k>=2*n-1:
                check(min(enough)==n+1-k%2,'sharp horizon')
    print('fixed graph',maps,'cut and horizon pairs /',readings,'lamps /',trials,'continuations')


def check_long():
    rng = Random(417)
    for _ in range(300):
        n = rng.randrange(1,50)*2+1
        g = [rng.randrange(0,500) for _ in range(rng.randrange(1,23))]
        w = tuple(rng.randrange(2) for _ in range(sum(g)))
        c = R.pack(n,g,w)
        t = R.representative(n,g,c)
        seen = list(R.restore(n,g,c))
        for k,s in zip(accumulate(g),seen):
            check(R.frame(n,w[:k])==s==R.frame(n,t[:k]),'long partitions')
            check(R.withdraw(n,sum(w)%(2*n),sum(w[k:]))==sum(w[:k])%(2*n),'known removal')
            check(R.compose(n,s,R.frame(n,w[k:]))==seen[-1],'concatenation')
        check(R.address(n,seen[-1])==active(n,w)[0],'direct probe')
    check([R.blind(5,20,r) for r in (0,1,5,10,20)]==[10,20,320,10240,1048576],'levels')
    check(R.count(5,[5]*4)==1296,'four spans')
    check(R.frame(5,[1]*5+[0]*15)==(0,2) and R.frame(5,[0]*20)==(0,0),'one hidden twist')
    check(R.pack(5,[0,1,0,2],[1,0,1])==R.pack(5,[1,2],[1,0,1]),'empty blocks')
    for f,args in [(R.pack,(4,[1],[0])),(R.pack,(5,[1],[])),(R.pack,(5,[1],[2])),
                   (R.split,(5,[5]*4,1296)),(R.sample,(5,-1)),(R.blind,(5,1,2)),
                   (R.count,(5,[-1])),(R.frame,(3,[False]))]:
        try:
            f(*args)
        except ValueError:
            continue
        raise AssertionError(f.__name__)
    print('PASS long replays 300, invalid inputs 8')


if __name__=='__main__':
    for n in (3,5,7,9):
        check_active(n)
    for n in (3,5,7):
        check_save(n,7)
    check_room()
    check_long()
