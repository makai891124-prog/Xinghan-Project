"""Independent cellular expansion, decoder tests and distance-free controls."""
from __future__ import annotations
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import product,combinations_with_replacement,groupby
from math import comb,prod
import argparse,ast,json

from check_reach import raw,make,evaluate,polynomial
from reach import pin,parts
from span import DIR,base
from tangent import lab,solve,pick
from foam import check

ONE=frozenset([(0,0,0)])
S=frozenset([(1,0,0),(0,1,0),(0,0,1)])
T=frozenset([(1,1,0),(0,1,1),(1,0,1)])
R=frozenset([(1,1,1)])


def times(f,g):
    out=set()
    for a,b,c in f:
        for x,y,z in g:
            out^={(a+x,b+y,c+z)}
    return frozenset(out)


D=times(S,S)^T
P=times(S,T)^R
BASIS=[(),(),(ONE,),(S,),(times(S,S),D),(times(S,times(S,S)),times(S,D),P)]


@lru_cache(None)
def possibilities(d,n):
    out=[frozenset()]
    for t in BASIS[n]:
        v=times(polynomial((0,0,0),d),t)
        out.extend([s^v for s in out])
    check(len(set(out))==len(out),"dependent basis")
    return tuple(out)


def cell(t,q):
    d,p=evaluate(t,q)
    return possibilities(d,len(q)).index(p)


def as_color(c):
    table=dict(zip((c[4],c[0],c[8]),(1,2,3)))
    return tuple(table[c[e]]for e in range(len(c)))


def physical_expand(net):
    """Iterative independent coloring of identified disks, then Euler counts."""
    n=len(net.sides[0].edge)
    parent=list(range(n))

    def root(i):
        while i!=parent[i]:
            parent[i]=parent[parent[i]]
            i=parent[i]
        return i

    for side in net.sides:
        rep={}
        for e,i in side.edge.items():
            parent[root(e)]=root(rep.setdefault(i,e))
        check(len(rep)==side.count,"invisible disk")

    adj={root(e):set()for e in range(n)}
    parts=[]
    for side in net.sides:
        names={i:root(e) for e,i in side.edge.items()}
        parts.append((side,tuple(names.values())))
        for t in side.constraints:
            u={names[i] for i in t}
            check(len(u)==3,"collapsed face")
            for i in u:
                adj[i].update(u-{i})
    for t in net.net:
        u=set(map(root,t))
        check(len(u)==3,"collapsed star")
        for i in u:
            adj[i].update(u-{i})
    order=sorted(adj,key=lambda i:(-len(adj[i]),i))
    stack=[{i:7 for i in adj}]
    assignments=[]
    while stack:
        f=stack.pop()
        j=min(order,key=lambda i: f[i].bit_count() if f[i]& (f[i]-1) else 4)
        if f[j] in (1,2,4):
            colors={e:f[root(e)].bit_length()-1 for e in range(n)}
            check(all(len({colors[e] for e in v})==3 for v in net.net),"star conflict")
            degrees=[]
            for missing in (2,1,0):
                total=sum(s.tetra-s.arcs+sum(colors[i]!=missing for i in names)
                          for s,names in parts)
                check(total%2==0,"half integer")
                degrees.append(total//2)
            assignments.append((colors,tuple(degrees)))
            continue
        for a in (1,2,4):
            if f[j]&a:
                g=f.copy()
                g[j]=a
                todo=[j]
                ok=True
                while todo and ok:
                    p=todo.pop()
                    for q in adj[p]:
                        if g[q]&g[p]:
                            g[q]^=g[p]
                            if not g[q]:
                                ok=False
                                break
                            if g[q] in (1,2,4):
                                todo.append(q)
                if ok:
                    stack.append(g)
    check(len(assignments) in (72,144),"term count")
    return assignments


def same_terms(t):
    return Counter((tuple(c[i]for i in range(len(c))),d)for c,d in t)


def unpack(k,w):
    g=make(k,w)
    t=physical_expand(g)
    if len(w)<=4:
        check(same_terms(t)==same_terms(raw(g)),"iterative coloring")
    check(len(t)==(144 if k=="D" else 72),"multiplicity")
    want={as_color(c)for c,_ in t}
    m=len(w)
    count=0
    for cap in (4,5):
        def ask(q):
            nonlocal count
            count+=1
            r=cell(t,q)
            check(r==answer(q),"coefficient disagreement")
            return r
        answer=lab(k,w)
        try:
            x=solve(m,cap,ask)
        except ValueError as exc:
            check(k=="D" and m and cap==4 and "indistinguishable" in str(exc),"unexpected refusal")
            continue
        check(not (k=="D" and m and cap==4),"guessed invisible bit")
        check(x["left"]==k and x["word"]=="".join(map(str,w)),"bit recovery")
        check(x["color"] in want,"not a compatible coloring")
    return count


def fast(t):
    """Pack each cleared homogeneous F2 numerator into a bit set by (x,y).
    Total degree is fixed, so the missing exponent is uniquely determined.
    Multiplication by a dot is a shift, identical terms cancel by XOR.
    """
    d=tuple(max([0]+[e[i]for _,e in t])for i in range(3))
    base=1+sum(d)+5
    def bits(p):
        return sum(1<<(a*base+b) for a,b,c in p)
    index=[{bits(p):i for i,p in enumerate(possibilities(d,n))} for n in range(6)]
    rows=[]
    for c,e in t:
        check(sum(e)==2,"inhomogeneous degree")
        factor=bits(polynomial((0,0,0),tuple(a-b for a,b in zip(d,e))))
        rows.append((tuple((base,1,0)[c[i]] for i in range(len(c))),factor))
    def read(q):
        f=0
        for a,z in rows:
            f^=z<<sum(a[i]for i in q)
        return index[len(q)][f]
    return read


def compare(k):
    """All probes on the two 84-edge films of the indicated type.
    Only group physical labels equal on every raw term in both films.
    """
    terms=[raw(make(k,(x,)))for x in (0,1)]
    grouped=defaultdict(list)
    for i in range(84):
        grouped[tuple(c[i] for t in terms for c,_ in t)].append(i)
    sizes={v[0]:len(v)for v in grouped.values()}
    slow=[lab(k,(x,)) for x in (0,1)]
    raw_cell=list(map(fast,terms))
    stats=[]
    for n in range(6):
        count=total=changes=0
        histogram=Counter()
        for q in combinations_with_replacement(sizes,n):
            freq=prod(comb(sizes[e]+len(list(g))-1,sizes[e]-1)for e,g in groupby(q))
            a,b=[f(q) for f in raw_cell]
            check((a,b)==tuple(f(q)for f in slow),"compressed numerator")
            if count%997==0:
                check((a,b)==tuple(cell(t,q)for t in terms),"packing")
            histogram[f"{a},{b}"]+=freq
            count+=1
            total+=freq
            changes+=freq*(a!=b)
        check(total==comb(83+n,n),"coverage")
        check((changes>0)==(n>=(5 if k=="D" else 4)),"first detection")
        stats.append(dict(dots=n,representatives=count,physical=total,changed=changes,
                          joint=dict(sorted(histogram.items()))))
    return dict(columns=len(sizes),stats=stats)


def axes():
    # Check the moment table used for the dark lower bound directly.
    out={}
    for k,t in zip("DY",(3,1)):
        p=pin(k)
        b=[[p.moment(i,j)[1]for j in p.axes] for i in p.axes]
        check(set(sum(b,[]))=={0,t},"pair constraints")
        out[k]=b
    return out


def stars():
    lean=(DIR.parent.parent/"Lean"/"FifteenJetNets.lean").read_text("utf8")
    for name,g in [("X",parts()["S"].net),("Y",parts()["Y"].net),("H",base(2).net)]:
        row=lean.split("def "+name+"stars : ")[1].splitlines()[0].split(":=")[1]
        check(tuple(ast.literal_eval(row.strip()))==g,"Lean stars")
    chosen={"D":(1,1),"C":(3,1),"S":(1,2),"Y":(2,2,1,1)}
    for k,u in chosen.items():
        c=pick(k,22 if k=="Y" else 18)
        check(tuple(c[i]for i in pin(k).axes[2:])==u,"axis agreement")


def audit():
    stars()
    cells=sum(unpack(k,w) for k in "DCS" for m in range(5) for w in product((0,1),repeat=m))
    long=[]
    for k in "DCS":
        for m in (17,76,300):
            w=tuple(((i*i+5*i+3)%19)&1 for i in range(m))
            c=unpack(k,w)
            long.append(dict(k=k,m=m,calls=c))
    small={k:compare(k) for k in "DCS"}
    return dict(dark_axes=axes(),calls=cells,long=long,paired=small)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    a=p.parse_args()
    r=audit()
    file=DIR/"tangent.json"
    if a.write:
        file.write_bytes((json.dumps(r,indent=2)+"\n").encode())
    check(json.loads(file.read_bytes())==r,"tangent changed")
    print("PASS",r["calls"],"small queries,",len(r["long"]),"long histories,",
          sum(z["representatives"]for q in r["paired"].values()for z in q["stats"]),"joint probes")
