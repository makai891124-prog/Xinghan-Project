"""Cross-check the belt construction without hardware or network access.

For a large web, replay a constant-size planar patch at each step. For
small webs also replay the whole rotation, expand the truncated product,
and clear the characteristic-two rational cell sum after the plan is fixed.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse
import json

from belt import attach, attach_rung, build, choose, index, meets, title
from check_moments import cleared, raw, section
from foam import check, faces, forms, reductions, truncated
from moments import movie, orient
from six import zipper
from spheres import belts, dual

HERE = Path(__file__).resolve().parent / "checks"


def cyclic(g):
    return Counter(map(orient,g))


def signature(m):
    # Disregard only the order in which the two zip endpoints or the
    # three triangular corners were encountered. Do not disregard pairings.
    pairs = list(zip(m[1::2],m[2::2]))
    if m[0] == "tri":
        return ("tri",tuple(sorted(pairs)))
    check(m[0] == "zip", "unexpected local action")
    return ("zip",m[1],tuple(sorted((tuple(sorted(m[2:4])),tuple(sorted(m[4:6]))))))


@lru_cache(None)
def moves(g):
    return {signature(m):r for m,r in reductions(g)}


@lru_cache(None)
def patch(letters):
    # This is a square cap and one strip, with a dummy cap at the lower rim.
    return tuple(tuple(letters[e] for e in v) for v in dual(belts(4,2)))


def local_geometry(k, film, base, names):
    """Independently replay the input as a succession of 16-vertex patches."""
    first = [names[(i,4*k)] for i in range(4)]
    cube = dual(belts(4,1))
    check(len(film)==4*k and len(set(base))==12, "incomplete movie")
    for l in range(k-1):
        def tag(x,y):
            if y == 8:
                return first[x]
            if y == 9:
                return 12*k+x  # temporary far-cap spokes, not in the movie
            return names[(4*l+x,4*l+y)]
        names16 = [tag(x,y) for x,y in index(2)]
        rank = {e:i for i,e in enumerate(sorted(names16))}
        check(len(rank)==24, "folded edge")
        h = patch(tuple(rank[e] for e in names16))
        for m in film[4*l:4*l+4]:
            check(max(m[1:])<12*k, "touched the dummy cap")
            h = moves(h)[signature((m[0],)+tuple(rank[e] for e in m[1:]))]
        # The four old equatorial edges remain. The remaining spokes give
        # the new north. Locate them by their two incident rim sectors.
        rim = [rank[tag(*sorted((4+i,4+(i+1)%4)))] for i in range(4)]
        bot = [rank[12*k+4+i] for i in range(4)]
        rows = []
        for e in rim:
            v, = (set(t) for t in h if e in t and not set(t).intersection(bot))
            rows.append(v)
        north = []
        for j in range(4):
            e, = rows[j-1]&rows[j]
            north.append(e)
        def cube_name(x,y):
            return north[x] if y == 4 else bot[x] if y == 5 else rank[tag(x+4,y+4)]
        labels = [cube_name(i,j) for i,j in index(1)]
        check(cyclic(h)==cyclic(tuple(labels[e] for e in v) for v in cube), "rotated remainder")
        rev = sorted(rank)
        first = [rev[e] for e in north]
    south = [names[(4*(k-1)+i,4*k+1)] for i in range(4)]
    def last(x,y):
        return first[x] if y==4 else south[x] if y==5 else names[(4*(k-1)+x,4*(k-1)+y)]
    labels = [last(i,j) for i,j in index(1)]
    h = tuple(tuple(labels[e] for e in v) for v in cube)
    check(cyclic(h)==cyclic(tuple(base[e] for e in v) for v in cube), "base map")
    for m in film[-4:]:
        h = moves(h)[signature(m)]
    check(not h, "open end")


def pulse_mask(n, rows):
    q = truncated(rows)
    target = sum(2 << (2*i) for i in range(n))
    mask = sum(int(target-(1<<(2*i)) in q)<<i for i in range(n))
    check(mask.bit_count()==len(q), "wrong polynomial grade")
    return mask


def column(k, b, names, small):
    g, film, dots, base = build(k,b)
    local_geometry(k,film,base,names)
    seed,rows,lab = forms(film)
    n = len(seed)
    check(n==k+3 and len(rows)==2*k+2 and len(lab)==12*k, "wrong counts")
    u,y,w,d = (lab[base[e]] for e in [0,6,9,2])
    v = y^w
    check({u,y,w,d}=={1,2,4,8} and rows[:4]==[u^y,v,u^d,u^v^d], "cube forms")
    extra = [lab[e] for e in dots]
    check(all(x<16 for x in extra), "new seed in a fixed dot")
    mask = pulse_mask(4,rows[:4]+extra)
    new = ((u^v)&mask).bit_count()%2
    for t in range(k-1):
        x = 1 << (4+t)
        check(set(rows[4+2*t:6+2*t])=={x^u,x^v}, "not the same transfer")
        if new:
            mask |= x
    answers = [(mask&lab[e]).bit_count()%2 for e in range(12*k)]
    check(all(answers[e]==((title(k,x)^title(k,y))>>b&1)
              for (x,y),e in names.items()), "closed formula")
    check(all(answers[x]^answers[y]^answers[z]==0 for x,y,z in g), "odd star")
    if small:
        # Fully expanded products for these sizes only.
        view = movie(g,film)
        check(mask==pulse_mask(n,rows+extra), "direct polynomial differs")
        return answers,view,dots
    return answers,None,dots


def plan(k, small):
    names = index(k)
    columns = [column(k,b,names,small) for b in range(4)]
    ws = [sum(row[e]<<b for b,(row,_,_) in enumerate(columns)) for e in range(12*k)]
    nbrs = defaultdict(list)
    for x,y in names:
        check(meets(k,x,y), "edge missing")
        nbrs[x].append(y)
        nbrs[y].append(x)
    if small:
        check(all(meets(k,x,y)==(y in nbrs[x])
                  for x in range(4*k+2) for y in range(4*k+2)), "extra edge")
    checks = []
    count = [0]*4
    for z,around in sorted(nbrs.items()):
        for x,y in combinations(sorted(around),2):
            i,j = (names[tuple(sorted((z,r)))] for r in (x,y))
            diff = ws[i]^ws[j]
            b = (diff & -diff).bit_length()-1
            check(b>=0, "indistinguishable edges")
            if small:
                ans = choose(k,z,x,y)
                check(ans["lamp"]==b and ans["words"]==[ws[i],ws[j]], "wrong choice")
                checks.append([z,x,y,i,j,b])
            count[b] += 1
    check(sum(count)==(36 if k==1 else 60*k-28), "missed pairs")
    return dict(k=k, edges=len(ws), queries=sum(count), choices=count),columns,checks


def cell_audit(info, columns, checks, all_insertions):
    k = info["k"]
    for bits,v,dots in columns:
        terms = raw(section(v,v))
        check(len(terms)==6*(2**k+1), "ordinary sector count")
        check(all(cleared(terms,dots+[e])==a for e,a in enumerate(bits)), "uninserted cell sum")
    # All positions at k<=3. At larger sizes take one actual insertion per lamp.
    subset = checks if all_insertions else [
        next(x for x in checks if x[-1]==b) for b,count in enumerate(info["choices"]) if count]
    for z,x,y,i,j,b in subset:
        _,v,dots = columns[b]
        h,first = zipper(v.net,i,j)
        check((h,first)==attach_rung(v.net,i,j), "local inverse differs")
        w = movie(h,(first,)+v.film)
        check(cleared(raw(section(w,w)),dots)==1, "inserted cell sum")
    info.update(cells=6*(2**k+1), checked_marks=48*k, checked_joins=len(subset))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    rows = []
    for k in (1,2,3,4,5,6,7,8,9,2026):
        info,columns,checks = plan(k,k<=9)
        if k<=5:
            cell_audit(info,columns,checks,k<=3)
        rows.append(info)
        print(k,info["queries"],info["choices"],info.get("checked_joins","-"),flush=True)
    example = attach(2026,0,1,4)
    check(len(example["net"])==16210 and len(example["half"])==8105, "large example")
    first = example["half"][0]
    _,e,i,a,j,b = first
    check(example["net"][-2:]==((e,b,a),(e,i,j)), "new stars")
    undo = {a:i,b:j}
    check(tuple(tuple(undo.get(z,z) for z in r) for r in example["net"][:-2])
          ==dual(belts(4,2026)), "large insertion does not undo")
    s,fs,l = forms(example["half"])
    check((len(s),len(fs))==(2029,4055) and len(example["dots"])==3, "large degree")
    mask = pulse_mask(4,fs[:4]+[l[e] for e in example["dots"]])
    # For lamp 2 every newer seed responds with 1.
    mask |= ((1 << len(s))-1) ^ 15
    check(fs[-1]==l[first[1]] and (fs[-1]&mask).bit_count()%2==1, "large inserted result")
    item = {"cases":rows, "selection":example["selection"], "dots":example["dots"]}
    result = (json.dumps(item,indent=2)+"\n").encode()
    file = HERE/"belt.json"
    if args.write:
        file.write_bytes(result)
    check(file.read_bytes()==result, "frozen result differs")
    print("PASS planar patches, four responses, marks and insertions")


if __name__ == "__main__":
    main()
