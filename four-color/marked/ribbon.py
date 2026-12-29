"""One marked rim edge per component, no coloring input. Stdlib, Python 3.10+.

A matching may be supplied independently of any colors. The solver explicitly
reports an odd complementary circuit instead of concluding global failure.
"""
from collections import Counter
from foam import check
import needle


def network(stars):
    stars=tuple(map(tuple,stars))
    check(all(len(s)==3 and len(set(s))==3 for s in stars),'three distinct edge names')
    ends={}
    for i,t in enumerate(stars):
        for a in t:
            check(type(a) is int and a>=0,'bad edge')
            ends.setdefault(a,[]).append(i)
    check(all(len(pair)==2 for pair in ends.values()),'closed network')
    check(set(ends)==set(range(len(ends))),'consecutive ids')
    return stars,ends


def circuits(stars,matching):
    """Each result lists nonmatching edges around one cycle in order."""
    stars,ends=network(stars)
    M=tuple(matching)
    check(all(type(x) is int and x in ends for x in M) and len(M)==len(set(M)),'matching edge')
    M=set(M)
    follow={e:[] for e in ends if e not in M}
    for t in stars:
        pair=[e for e in t if e not in M]
        check(len(pair)==2,'need one center per star')
        a,b=pair
        follow[a].append(b)
        follow[b].append(a)
    unseen=set(follow)
    out=[]
    for root in sorted(follow):
        if root not in unseen:continue
        at=root
        part=[]
        while at in unseen:
            unseen.remove(at)
            part.append(at)
            u,v=follow[at]
            at=u if u in unseen else v
        # A last step may point to the predecessor, including the two-edge case.
        check(root in follow[part[-1]],'open component')
        out.append(tuple(part))
    check(not unseen,'missed edge')
    return tuple(out)


def net(ring,d):
    return (sum(d[e] for e in ring[::2])-sum(d[e] for e in ring[1::2]))%3


def contributes(cycles,d):
    return int(all(len(c)%2==0 and net(c,d)!=0 for c in cycles))


def anchors(n,cycles):
    seed=[0]*n
    for c in cycles:seed[c[0]]=1
    return tuple(seed)


def solve(stars,M):
    stars,ends=network(stars)
    M=tuple(M)
    parts=circuits(stars,M)
    bad=[c for c in parts if len(c)%2]
    if bad:
        return {'status':'odd','circuits':parts,'odd':tuple(bad)}
    seed=anchors(len(ends),parts)
    check(contributes(parts,seed)==1,'initial sum')
    row=needle.choose(stars,M,seed)
    check(row is not None,'an odd sum must have a live branch')
    centers=set(M)
    check(all(e in centers or seed[e]==k for e,k in enumerate(row['d'])),'anchors moved')
    check(needle.evaluate(stars,row['d'])==1,'back-check')
    return dict(row,status='ok',seed=seed,circuits=parts)


def all_matchings(stars):
    """Optional exact cross-check, potentially exponential. No search for a coloring."""
    stars,ends=network(stars)
    def walk(free,pos):
        if not free:
            yield tuple(sorted(pos))
            return
        for i in stars[min(free)]:
            a,b=ends[i]
            if a in free and b in free:
                yield from walk(free-{a,b},pos+(i,))
    yield from walk(set(range(len(stars))),())


def count(stars,d):
    stars,ends=network(stars)
    check(len(ends)==len(d) and all(type(i) is int and i>=0 for i in d),'dot table')
    yes=all_even=total=0
    for M in all_matchings(stars):
        c=circuits(stars,M)
        total+=1
        all_even+=int(all(len(t)%2==0 for t in c))
        yes+=contributes(c,d)
    return dict(total=total,even=all_even,hits=yes,reading=yes%2)


def cubes(k):
    """Chain of cubes, two consecutive modules joined by a 2-edge splice on a rung.

    All rim edges remain in the original squares. The exchanged ends stay
    in the matching. Each block uses 8 vertices, 12 edges and two roots.
    """
    check(type(k) is int and k>=1,'positive module count')
    def u(i,r,j):return 8*i+4*r+j%4
    stars=[[] for _ in range(8*k)]
    M=[]
    def add(e,a,b):
        stars[a].append(e)
        stars[b].append(e)
    for i in range(k):
        for j in range(4):
            add(12*i+j,u(i,0,j),u(i,0,j+1))
            add(12*i+j+8,u(i,1,j),u(i,1,j+1))
            e=12*i+j+4
            M.append(e)
            if j==1 and i+1<k:
                add(e,u(i,0,1),u(i+1,0,3))
            elif j==3 and i:
                add(e,u(i,1,3),u(i-1,1,1))
            else:
                add(e,u(i,0,j),u(i,1,j))
    return tuple(map(tuple,stars)),tuple(M)


def demo(k):
    stars,M=cubes(k)
    r=solve(stars,M)
    check(r['status']=='ok' and len(r['circuits'])==2*k,'cube cycle decomposition')
    dist=Counter(r['d'])
    result=dict(cubes=k,nodes=8*k,cycles=2*k,choices=len(r['trace']),
                dots=sum(r['d']),marked=dist[1]+dist[2],
                peak_left=r['left'],peak_right=r['right'],width=r['width'])
    if k<=2:result.update(count(stars,r['d']))
    return result


if __name__=='__main__':
    for k in (1,2,10,100):
        print(demo(k))
