"""Independent cell audit on 121 vertex splices and 121 edge splices.

The full ordered pairs are retained. No calculation here is an input to
contact.summarize or to the general theorem.
"""
from __future__ import annotations
from collections import Counter
from itertools import combinations_with_replacement
import argparse
import json
from check_moments import cleared, raw, section
from contact import blocks, DIR, study, summarize, edge_capacity
from dataclasses import replace
from foam import faces, check
from graft import merged, Piece
from spheres import belts, dual


def glued(a,b,vertex):
    start = max(a.sides[0].edge)+1
    cast = {i:start+i for i in b.sides[0].edge}
    e,f,g = a.net[0]
    x,y,z = b.net[0]
    if vertex:
        pairs = [(e,x),(f,z),(g,y)]
        for u,v in pairs:
            cast[v] = u
        net = a.net[1:]+tuple(tuple(cast[i] for i in t) for t in b.net[1:])
    else:
        pairs = [(e,x)]
        la = tuple(tuple(cast[x] if j==0 and i==e else i for i in t)
                   for j,t in enumerate(a.net))
        rb = tuple(tuple(e if j==0 and i==x else cast[i] for i in t)
                   for j,t in enumerate(b.net))
        net = la+rb
    faces(net)
    sides = tuple(merged(u,v,cast,pairs,vertex) for u,v in zip(a.sides,b.sides))
    rim = {i for t in net for i in t}
    for side in sides:
        check(set(side.edge)==rim, "physical edges changed")
        check(set(side.edge.values())==set(range(side.count)), "invisible facet")
        check(2*side.arcs==len(net)+4*side.tetra, "seam count")
    return Piece(net,sides,()),cast


def witnesses(a,b,vertex,receipt):
    obj,cast = glued(a,b,vertex)
    terms = raw(obj)
    check(terms, "examples should even have compatible records in the dark cases")
    deg, = {sum(x) for c,x in terms}
    tests = 0
    if receipt is not None:
        dots = receipt["left"]+[cast[i] for i in receipt["right"]]
        check(len(dots)==deg and cleared(terms,dots), "claimed one did not clear")
        tests = 1
    elif deg>=0:
        # All distinct physical edge multisets, including repeats and no-dot tests.
        # For speed, equal columns on the entire set of cell states can be reused.
        edges = sorted(obj.sides[0].edge)
        bins = {}
        for e in edges:
            bins.setdefault(tuple(c[e] for c,w in terms), e)
        for dots in combinations_with_replacement(bins.values(),deg):
            tests += 1
            check(not cleared(terms,dots), "missed a nonzero marking")
    return dict(degree=deg,states=len(terms),cleared=tests)


def verify_reader(result):
    source=(DIR.parent/"contact.html").read_text("utf8")
    raw_data=source.split('<script type="application/json" id="evidence">',1)[1].split("</script>",1)[0]
    record=json.loads(raw_data)
    graph=record.pop("plane")
    check(json.dumps(record,separators=(",",":"))==json.dumps(result,separators=(",",":")),
          "stale interactive table")
    _,u,_=next(blocks())
    p=section(u,u)
    net,_=glued(p,p,True)
    points=graph["pos"]
    check(len(points)==len(net.net)==46,"wrong number of drawing vertices")
    seen={}
    for i,t in enumerate(net.net):
        for e in t:
            seen.setdefault(str(e),[]).append(i)
    check(graph["ends"]==seen and len(seen)==69,"drawing does not use this graph")
    # Exact integer check for crossings and for a vertex on a nonincident segment.
    def area(i,j,k):
        (x,y),(s,t),(u,v)=(points[z] for z in (i,j,k))
        return (s-x)*(v-y)-(t-y)*(u-x)
    for i,j in seen.values():
        for k,l in seen.values():
            if len({i,j,k,l})<4:
                continue
            check(area(i,j,k)*area(i,j,l)>0 or area(k,l,i)*area(k,l,j)>0,
                  "drawing intersection")
        for k,(x,y) in enumerate(points):
            if k not in (i,j) and not area(i,j,k):
                (s,t),(u,v)=points[i],points[j]
                check((x-s)*(x-u)+(y-t)*(y-v)>0, "vertex on edge")
    for t in result["vertex"]["tests"]:
        if "lit" in t:
            for v in net.net:
                check(sum(x in t["lit"] for x in v) in (0,2), "broken response cycle")


def audit():
    # First fix all predicted outputs, including actual marks for every positive one.
    result = study()
    data = {}
    individual = {}
    for i,u,c in blocks():
        check(u.net==dual(belts(4,3)), "wrong reference net")
        obj=section(u,u)
        terms=raw(obj)
        check(terms and all(sum(x)==c.degree for _,x in terms), "degree")
        if c.degree==0:
            check(cleared(terms,[])==int(c.kind!="N"), "wrong unmarked test")
        data[c.kind]=(obj,len(terms))
        direct=[]
        for j in range(3):
            t=u.net[0]
            v=replace(u,net=(t[j:]+t[:j],)+u.net[1:])
            q=summarize(v,v)
            direct.append(edge_capacity(q.kind))
        individual[c.kind]=direct
    check(len(set(map(tuple,individual.values())))==10,"wrong number of edge triples")
    check(individual["3"]==individual["2*"]==[2,2,2],"lost comparison")
    for r in result["types"]:
        r["states"]=data[r["kind"]][1]
        r["three_edges"]=individual[r["kind"]]
    for title,vertex in [("vertex",True),("edge",False)]:
        totals=Counter()
        for rec in result[title]["tests"]:
            a,b=rec["pair"]
            left,m=data[a]
            right,n=data[b]
            out=witnesses(left,right,vertex,rec["marks"])
            check(out["states"]*(6 if vertex else 3)==m*n,"wrong number of records")
            rec.update(out)
            if title=="vertex" and (a,b) in [("1A","2A"),("1A","2C"),("0","2*"),("0","3")]:
                actual,_=glued(left,right,True)
                check(out["degree"]==1, "example budget")
                terms=raw(actual)
                rec["lit"]=[i for i in sorted(actual.sides[0].edge) if cleared(terms,[i])]
                check(bool(rec["lit"])==(rec["marks"] is not None),"one-dot audit")
            totals["hits"] += int(rec["marks"] is not None)
            totals["negative_degree"] += int(out["degree"]<0)
            totals["cleared"] += out["cleared"]
            totals["states"] += out["states"]
        print(title,dict(totals),flush=True)
        result[title]["counts"]=dict(totals)
    verify_reader(result)
    return result


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--write",action="store_true")
    args=parser.parse_args()
    data=(json.dumps(audit(),separators=(",",":"))+"\n").encode()
    file=DIR/"contact.json"
    if args.write:
        with file.open("xb") as f:
            f.write(data)
    else:
        check(file.read_bytes()==data,"different contact table")
    print("PASS identical host, all 242 ordered contacts")
