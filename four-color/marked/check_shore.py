"""Independent face tracing and full error tests for the local protocol."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement as pairs, product
from random import Random
import argparse,json

from frames import model,pullback,network
from foam import check
from span import DIR
from check_echo import raw,assembly,cleared
from frames import move
from shore import runs,deal,schedule,fees,one,two,adaptive,fixed,fixed_pairs,bright,direction


def rings(net):
    """Follow the other turn around the trivalent rotation system."""
    ends=defaultdict(list)
    for i,t in enumerate(net):
        for j,a in enumerate(t):
            ends[a].append((i,j))
    step={}
    for a,((i,j),(k,l)) in ends.items():
        step[i,j]=k,(l-1)%3
        step[k,l]=i,(j-1)%3
    cycles=[]
    while step:
        p=start=next(iter(step))
        edge=[]
        while p in step:
            i,j=p
            edge.append(net[i][j])
            p=step.pop(p)
        check(p==start and len(set(edge))==len(edge),"bad disc")
        cycles.append(edge)
    check(len(cycles)+len(net)==len(ends)+2,"Euler")
    return cycles


def dist(m):
    D={}
    for ring in rings(network(m)):
        for i,j in pairs(range(len(ring)),2):
            p=tuple(sorted((ring[i],ring[j])))
            D[p]=min(D.get(p,100),j-i,len(ring)+i-j)
    return D


def colors(m):
    tables=[model(i,[0]*m) for i in range(8)]
    change=[model(i,[1]*m) for i in range(8)]
    D=dist(m)
    status=Counter(D.values())
    check([status[i] for i in range(6)]==[36+12*m,72+24*m,68+20*m,
          13*m+20 if m else 12,10*max(0,m-1),5*max(0,m-1)],"face distances")
    check(all(not all(t.bit(*p) for t in tables) for p in D),"common local pair")
    for i,t in enumerate(tables):
        def ask(a,b):
            check(D[tuple(sorted((a,b)))]<=2,"chart address")
            return t.bit(a,b)
        check(direction(ask)==i and t.bit(*bright(ask))==1,"read frame")
        for j in range(1,m+1):
            check(D[tuple(sorted(one(j)))]==2,"real single")
            if i&2:
                check(t.bit(*one(j))==0 and change[i].bit(*one(j))==1,"sign")
    z,u=pullback([0]*m),pullback([1]*m)
    bridge=[]
    movement=[Counter() for _ in tables]
    for p,d in D.items():
        a,b=p
        bits=sorted(set((j-36)//12+1 for j in p if z[j]!=u[j]))
        if len(bits)==2:
            x,y=bits
            check(y==x+2 and p==two(x,y) and d==4,"unexpected comparison")
            bridge.append(p)
        if len(bits)==1:
            check(all(z[j]<18 for j in p if z[j]==u[j]),"far constant")
        if not bits:
            continue
        values=list(product((0,1),repeat=len(bits)))
        for i,t in enumerate(tables):
            vals=[]
            for bs in values:
                def lift(j):
                    if z[j]==u[j]:
                        return j
                    return (z,u)[bs[bits.index((j-36)//12+1)]][j]
                vals.append(t.bit(lift(a),lift(b)))
            if not i&2 or d<=1:
                check(len(set(vals))==1,"through a short path")
            if len(bits)==2 and i&2:
                check(vals==[1,0,0,1],"parity")
            if len(set(vals))>1:
                movement[i][d]+=1
    check(len(bridge)==max(0,m-2),"missing decagon")
    initials=[tuple(t.bit(*p) for p in D if D[p]<=1) for t in tables]
    check(len(set(initials))==2,"wrong orientation count")
    return dict(m=m,sites=len(D),by_distance=[status[i] for i in range(6)],
                compare=sorted(bridge),P2_moving=[movement[2][i] for i in range(6)])


def states():
    data=[]
    for m in range(7):
        D=dist(m)
        sig=defaultdict(set)
        for f,w in product(range(8),product(range(2),repeat=m)):
            t=model(f,w)
            row=bytes(t.bit(*p) for p in D)
            for k in [1,2,4,5]:
                sig[k].add(bytes(b for b,d in zip(row,D.values()) if d<=k))
        counts=[len(sig[k]) for k in [1,2,4,5]]
        check(counts==[2]+[4+4*2**m]*3,"same face classes")
        data.append([m,*counts])
    return data


def surface():
    count=checks=0
    for m in (2,3):
        for f in range(8):
            w=tuple((f+k//2)%2 for k in range(m))
            t=raw(assembly(w,move(f)))
            table=model(f,w)
            count+=1
            for p in dist(m):
                check(cleared(t,p)==table.bit(*p),"cell formula on a shared face")
                checks+=1
    return dict(assemblies=count,values=checks)


def allocations():
    tests=0
    for n in range(1,4):
        for d in range(8):
            feasible=set()
            for choice in product(range(n),repeat=d):
                a=[0]*n
                for i,r in enumerate(choice):
                    a[r]+=2**i-1
                feasible.add(tuple(sorted(a)))
            for need in combinations_with_replacement_positive(n):
                ok=any(all(x<=y for x,y in zip(need,a)) for a in feasible)
                check(ok==(deal(need,d) is not None),"greedy")
                tests+=1
    return tests


def combinations_with_replacement_positive(n):
    return pairs(range(1,16),n)


def trial(m,h,rad,words,mode=2,e=1,exhaustive=True):
    h=sorted(h)
    path=runs(m,h,rad)
    budget=fees(path,e)
    D=dist(m)
    fp=fixed_pairs(path,e)
    check(all(D[tuple(sorted(p))]<=rad for p in fp),"illegal fixed test")
    check(len(fp)==budget["fixed"],"fixed length")
    ans=Counter()
    worst=0
    rng=Random(m*100+len(h))
    for num,w in enumerate(words):
        hidden=dict(zip(h,w))
        source=tuple(hidden.get(i,i%2) for i in range(1,m+1))
        v=model(mode,source)
        for name,solve,count,qty in (("adaptive",adaptive,budget["adaptive_one"],1),
                                     ("fixed",fixed,budget["fixed"],e)):
            masks=([()]+list(combinations(range(count),1)) if exhaustive and qty==1
                   else [tuple(rng.sample(range(count),qty))])
            for bad in masks:
                k=0
                def ask(a,b):
                    nonlocal k
                    check(D[tuple(sorted((a,b)))]<=rad,"illegal question")
                    if name=="fixed":
                        check((a,b)==fp[k],"chosen after the fact")
                    answer=v.bit(a,b)^int(k in bad)
                    k+=1
                    return answer
                out,log=solve(path,ask,*(() if name=="adaptive" else (e,)))
                check(out==hidden and len(log)==k<=count,"decode")
                ans[name]+=1
                if name=="adaptive":
                    worst=max(worst,k)
    if exhaustive:
        check(worst==budget["adaptive_one"],"did not reach worst case")
    return dict(m=m,unknown=h,radius=rad,frame=mode,e=e,adaptive_worst_observed=worst,
                sizes=list(map(len,path)),budget=budget,allocation=schedule(path),calls=dict(ans))


def trials():
    rng=Random(7217)
    data=[]
    for m,h,r in [(10,range(1,11),2),(10,range(1,11),4),
            (17,[*range(1,16,2),2,4,6],4),(17,[*range(1,18,2),2,4],4)]:
        data.append(trial(m,h,r,product((0,1),repeat=len(h))))
    for e,f in product((0,1,2,5),(2,3,6,7)):
        m=82
        h=sorted(rng.sample(range(1,m+1),58))
        words=[tuple(rng.randrange(2) for i in h) for _ in range(18)]
        data.append(trial(m,h,4,words,f,e,False))
    return data


def allchecks():
    return dict(geometry=[colors(m) for m in [*range(13),17,19,25,82,200]],classes=states(),
                polynomial=surface(),allocations=allocations(),trials=trials())


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    a=p.parse_args()
    r=allchecks()
    file=DIR/"shore.json"
    if a.write:
        file.write_bytes((json.dumps(r,indent=2)+"\n").encode())
    check(json.loads(file.read_bytes())==json.loads(json.dumps(r)),"evidence changed")
    print("PASS",sum(sum(q["calls"].values()) for q in r["trials"]),"decodes",
          r["allocations"],"allocations",r["polynomial"]["values"],"surface cells")
