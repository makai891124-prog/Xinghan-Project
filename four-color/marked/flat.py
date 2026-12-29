"""Find actual paired dots by cutting a table of binary projections.

A zero in the design path is allowed. The physical read always tests one.
No sector enumeration is needed once the list of binary projections and
its component requests have been supplied by sector.py.
"""
from __future__ import annotations
from collections import Counter
import json

from foam import check
from residue import system,strip
from sector import sectors,score,dot
from moments import movie
from spheres import dual,belts
from reach import physical


def smaller(t,ids,k,order=None):
    """Pick ANY changing bit, descend along the smaller nonempty side."""
    check(type(k) is int and k>=0 and ids and len(set(ids))==len(ids),"empty or repeated rows")
    order=t.axes if order is None else tuple(order)
    steps=[]
    for j in range(k):
        for e in order:
            white=[i for i in ids if not dot(t.label[e],i)]
            black=[i for i in ids if dot(t.label[e],i)]
            if white and black:
                break
        else:
            raise ValueError("no separating edge")
        b=int(len(black)<len(white))
        ids=black if b else white
        steps.append(dict(edge=e,bit=b,thin=len(white),thick=len(black),remain=ids))
    return steps,ids


def pattern(t,ids,edges):
    return Counter("".join(str(dot(t.label[e],u))for e in edges)for u in ids)


def try_path(t,rows,base,order=None):
    """Return a positive certificate or explain this prefix's limitation."""
    base=tuple(base)
    check(all(e in t.label for e in base),"unknown edge")
    check(t.degree2%2==0 and t.degree2>=0,"degree")
    k,r=divmod(t.degree2//2-len(base),2)
    check(k>=0 and not r,"wrong remaining budget")
    ids=[x.projection for x in rows if x.accepts(base)]
    out=dict(base=list(base),count=len(ids),k=k,ids=ids)
    if not ids:
        return dict(out,status="empty")
    check(len(ids)>=1<<k,"degree incompatibility")
    steps,final=smaller(t,ids,k,order)
    probes=[s["edge"]for s in steps]
    q=base+tuple(e for e in probes for _ in range(2))
    hit=score(rows,q)
    check(hit==len(final)%2,"corner parity")
    guarantee=len(ids)<(2<<k)
    if guarantee:
        check(len(final)==hit==1,"one-row guarantee")
    status="one" if hit else "even_corner"
    return dict(out,status=status,steps=steps,probes=probes,dots=list(q),guarantee=guarantee,
                physical=[x.projection for x in rows if x.accepts(q)])


def prefix_for(t,r):
    return tuple(next(e for e in t.axes if r.move[e]==1<<j)
                 for j in range(r.components) if r.need>>j&1)


def first(t,rows=None):
    """A focused proposal using one dot per odd-request component."""
    if t.degree2<0 or t.degree2%2:
        return dict(status="degree")
    if rows is None:
        rows=list(sectors(t))
    seen=set()
    attempts=[]
    for r in sorted(rows,key=lambda x:x.need.bit_count()):
        if r.genus or 2*r.need.bit_count()>t.degree2:
            continue
        q=tuple(sorted(prefix_for(t,r)))
        if q in seen:
            continue
        seen.add(q)
        z=try_path(t,rows,q)
        attempts.append(z)
        if z["status"]=="one":
            return dict(status="one",proposal=z,tried=len(attempts))
    return dict(status="undecided",tried=len(attempts))


def rarest(t,rows=None):
    """Two choices for prefix length. No search among longer prefixes.
    This variant chooses a smallest nonempty part over all axis cuts.
    Failure to find a marking has no negative force.
    """
    if t.degree2<0 or t.degree2%2:
        return dict(status="degree")
    D=t.degree2//2
    if rows is None:
        rows=list(sectors(t))
    for prefix in ([()] if D%2==0 else [(e,) for e in t.axes]):
        ids=[r.projection for r in rows if r.accepts(prefix)]
        if not ids:
            continue
        path=[]
        for _ in range(D//2):
            cnt=Counter((e,dot(t.label[e],v)) for e in t.axes for v in ids)
            n,e,b=min((n,e,b)for (e,b),n in cnt.items())
            check(2*n<=len(ids),"no changing axis")
            ids=[v for v in ids if dot(t.label[e],v)==b]
            path.append(e)
        out=try_path(t,rows,prefix,tuple(path)+t.axes)
        check(path==out["probes"],"different path")
        if out["status"]=="one":
            return dict(status="one",proposal=out)
    return dict(status="undecided")


def affine(ids):
    """Nonempty set. Shift the origin, then test the size of its binary span."""
    check(ids and len(set(ids))==len(ids),"expected nonempty set")
    piv={}
    for v in ids:
        x=v^ids[0]
        while x.bit_length() in piv:
            x^=piv[x.bit_length()]
        if x:
            piv[x.bit_length()]=x
    return len(ids)==1<<len(piv),tuple(piv.values())


def cycles(t,net,ids):
    """Active cycles in an affine family of physical photos."""
    ok,basis=affine(ids)
    check(ok,"table not affine")
    mask={e:sum(dot(v,l)<<j for j,v in enumerate(basis)) for e,l in t.label.items()}
    root={e:dot(l,ids[0]) for e,l in t.label.items()}
    adj={}
    for u in net:
        active=[e for e in u if mask[e]]
        check(sum(root[e] for e in u)==2 and len(active) in (0,2),"local projection")
        if not active:
            continue
        a,b=active
        check(mask[a]==mask[b] and root[a]!=root[b],"inconsistent transition")
        adj.setdefault(a,[]).append(b)
        adj.setdefault(b,[]).append(a)
    check(set(adj)=={e for e,k in mask.items() if k} and all(len(v)==2 for v in adj.values()),
          "active edges")
    result=[]
    seen=set()
    for e in sorted(adj):
        if e in seen:
            continue
        w=[]
        x=e
        while x not in seen:
            seen.add(x)
            w.append(x)
            x=next((j for j in adj[x]if j not in seen),e)
        check(w[0] in adj[w[-1]] and not len(w)%2,"open or odd path")
        result.append(dict(toggle=mask[e],edges=w))
    return dict(origin=ids[0],basis=list(basis),cycles=result)


def prism():
    # A fixed 12-vertex example, independent of randomized search order.
    g=dual(belts(6,1))
    g=tuple(g[i] for i in (1,9,8,5,10,2,3,7,4,0,11,6))
    a=movie(g,(("zip",7,11,12,8,9),("zip",11,10,10,14,15),
               ("zip",8,4,4,6,5),("zip",14,13,13,16,17),
               ("zip",1,16,16,3,2),("zip",5,0,0,2,2)))
    return a


def small():
    a=prism()
    t=system(a,a)
    desired=(5,4,2,7,16,10)
    from residue import rebase
    t=rebase(t,desired)
    check(t.axes==desired,"axes")
    return t


def demo():
    t=small()
    rows=list(sectors(t))
    z=try_path(t,rows,[])
    z.update(axes=list(t.axes),histogram=pattern(t,z["ids"],z["probes"]))
    d=strip("D",())
    ids=[r.projection for r in sectors(d)if not r.genus]
    return dict(prism=z,flat=cycles(d,physical(0),ids))


if __name__=="__main__":
    print(json.dumps(demo(),indent=2))
