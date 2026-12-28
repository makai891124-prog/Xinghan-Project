"""Common continuations of two fixed histories. CPython 3.10+, offline.

Build the response classes by sparse arithmetic, before any enumeration.
Independently compare with unpinned, formal three-variable cell sums.
These checks are on examples; the universal algebraic statements are in Lean.
"""
from __future__ import annotations
from collections import Counter
from dataclasses import replace
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
import argparse, json
from foam import faces,check
from six import zipper
from moments import movie,coordinates,certificate,weights,times_linear,total_degree
from spheres import dual,belts
from check_moments import audit,cleared,raw,section
from check_foam import poly

HERE=Path(__file__).resolve().parent/'checks'
DELTA=set(permutations((2,1,0)))

def crown(p,n,d):
    """At the cut retain one trace bit; above the cut retain both bits."""
    return tuple(sorted((i,f) for i,x in p.items()
                 if (f:=(x if total_degree(i)+d>3*n else
                         (int(x!=1) if total_degree(i)+d==3*n else 0)))))

def view(a,b):
    keys,lab,rows,d2=coordinates(a,b)
    check(d2%2==0 and d2>=2,'need a positive integral dot count')
    n=len(keys)-2
    D=d2//2
    p=weights(rows)
    check(p,'example has no weight')
    single={e:crown(times_linear(p,c,1),n,D-1) for e,c in lab.items()}
    double={e:crown(times_linear(p,c,2),n,D-2) for e,c in lab.items()}
    return keys,lab,rows,p,D,single,double

def quotient(terms,dots):
    """Exact division of the cleared sum in F2[p,q,s], lexicographic order."""
    common=[max([0]+[x[i] for _,x in terms]) for i in range(3)]
    den=poly((0,0,0),common)
    num=set()
    for c,w in terms:
        q=Counter(c[i] for i in dots)
        num^=poly(tuple(q[i] for i in range(3)),[a-b for a,b in zip(common,w)])
    high=max(den)
    result=set()
    while num:
        delta=tuple(a-b for a,b in zip(max(num),high))
        check(min(delta)>=0,'not a polynomial')
        result.add(delta)
        num^={tuple(x+y for x,y in zip(k,delta)) for k in den}
    return result

def clock(r):
    if r['status'] in ('zero_function','forced_zero'):
        return None
    M=r['threshold']
    D=r['twice_budget']//2
    return M+(D-M)%3

def support(terms,edges):
    v={tuple(c[e] for e in sorted(edges)) for c,_ in terms}
    check(len(v)==len(terms),'a named boundary had multiple extensions')
    return v

def reanchor(a,b,table,D,J):
    # Select each edge from both endpoints, retaining cyclic order.
    answer={}
    for star in a.net:
        for i,e in enumerate(star):
            net=(star[i:]+star[:i],)+tuple(t for t in a.net if t!=star)
            r=certificate(replace(a,net=net),replace(b,net=net))
            check(clock(r)==J,'changed first compatible degree')
            M=r['threshold']
            check(answer.setdefault(e,M)==M and 0<=J-M<=2,'chart bound')
            if J==D:
                check(M+table[e]==D,'reserve mismatch')
    return [answer[e] for e in sorted(answer)]

def profile(a,b):
    keys,lab,rows,p,D,single,double=view(a,b)
    E=sorted(lab)
    check(E==list(range(len(E))),'expected consecutive edge names')
    r=certificate(a,b)
    J=clock(r)
    mark=r['base_dots']+[keys[0]]*(J-r['threshold'])
    groups={}
    for e in E:
        groups.setdefault(single[e],[]).append(e)
    R={e:int(bool(single[e]))+int(bool(double[e])) for e in E}
    if D>=2 and J==D:
        levels=[tuple(sorted(R[e] for e in t)) for t in a.net]
        check(set(levels)<={(0,0,0),(0,1,1),(1,1,1),(1,2,2),(2,2,2)},'local charge')
    at=reanchor(a,b,R,D,J)
    # Start the independent audit only after the sparse predictions.
    terms=audit(a,b,r)
    ans=quotient(terms,mark)
    check(ans==({(0,0,0)} if J==D else DELTA),'wrong first polynomial')
    rest=list(combinations_with_replacement(E,D-1))
    values={ds:cleared(terms,ds) for ds in combinations_with_replacement(E,D)}
    direct={e:tuple(values[tuple(sorted((e,)+ds))] for ds in rest) for e in E}
    for e in E:
        check(bool(single[e])==any(direct[e]),'single visibility')
        check(bool(double[e])==any(v for ds,v in values.items() if ds.count(e)>=2),'double')
    for e,f in combinations(E,2):
        check((single[e]==single[f])==(direct[e]==direct[f]),'wrong merge')
    data=dict(D=D,M=r['threshold'],J=J,dots=mark,axes=keys,rows=rows,
              coefficient_table=sorted(p.items()),polynomial=sorted(ans),states=len(terms),
              codes=list(groups.values()),unused=[e for e in E if not single[e]],
              anchor_minimum=at,reserves=([R[e] for e in E] if J==D else None),
              checks=len(values),one_pairs=[list(t) for t,v in values.items() if v])
    return data,terms

def together(a,x,y):
    h,first=zipper(a.net,x,y)
    return movie(h,(first,)+a.film)

def survey(a,old):
    # This part only covers common rungs drawn in one face of the old sphere.
    _,lab,_,_,D,single,_=view(a,a)
    pairs=sorted({tuple(sorted(v)) for f in faces(a.net) for v in combinations(f,2)})
    out=Counter()
    hits={}
    for i,j in pairs:
        v=together(a,i,j)
        r=certificate(v,v)
        terms=audit(v,v,r)
        check(r['twice_budget']==2*(D-1),'degree shift')
        surviving=sum(c[i]!=c[j] for c,_ in old)
        check(len(terms)==surviving,'insertion states')
        ok=single[i]!=single[j]
        check(ok==(r['status']=='one'),'signature prediction')
        ds=[e for e in sorted(v.labels) if cleared(terms,[e])]
        check(D==2 and bool(ds)==ok,'unanchored degree')
        if surviving==len(old):
            check(clock(r)==(D-1 if ok else D+2),'one step or three')
            cat='full'
            if not ok:
                # Place two extra dots on the new rung, keeping the old dots.
                orig=certificate(a,a)['dots']
                rung=v.film[0][1]
                check(quotient(terms,orig)==set(),'nonzero degree-one term')
                check(quotient(terms,orig+[rung,rung])==DELTA,'expected Delta')
        else:
            cat='some' if surviving else 'empty'
        out[cat+('/yes' if ok else '/no')]+=1
        hits[f'{i}-{j}']=[surviving,len(ds)]
    return dict(count=len(pairs),groups=dict(out),tests=hits)

def task(src):
    start=movie(src['net'],src['film'])
    fixed=together(start,*src['join'])
    alt=movie(fixed.net,src['alternate'])
    record={}
    calc={}
    for tag,a,b in [('start',start,start),('direct',fixed,fixed),('other',alt,alt)]:
        record[tag],calc[tag]=profile(a,b)
    record['join']=fixed.film[0]
    record['survey']=survey(start,calc['start'])
    i,j=src['join']
    x,y=record['start'],record['direct']
    check(all(c[i]!=c[j] for c,_ in calc['start']),'lost states')
    check(x['states']==y['states'] and y['D']==1 and y['J']==4,'wrong example')
    check(not y['one_pairs'],'expected complete cancellation')
    check(support(calc['start'],start.labels)==support(calc['direct'],start.labels),'row identity')
    return record,calc,start,fixed,alt

def main():
    src=json.loads((HERE/'two-clocks.json').read_bytes())
    low,t16,u16,v16,w16=task(src['n16'])
    high,t24,u24,v26,w26=task(src['n24'])
    check(v26.film[:6]==w26.film[:6] and v26.film[6]!=w26.film[6],'prefix')
    check([len(f.labels) for f in (u16,v16,u24,v26)]==[24,27,36,39],'wiring')
    check(all((q.seeds,sum(m[0]=='zip' for m in q.film))==(5,9) for q in (v26,w26)),
          'different geometric costs')
    cross,cross_terms=profile(v26,w26)
    high['mixed']=cross
    a,b=(support(t24[name],v26.labels) for name in ['direct','other'])
    ab=support(cross_terms,v26.labels)
    check(ab==a&b and [len(a),len(b),len(ab)]==[18,18,12],'joint rows')
    rev=raw(section(w26,v26))
    check(support(rev,v26.labels)==ab,'mirror')
    lit={e for (e,) in cross['one_pairs']}
    check(all(cleared(rev,[e])==int(e in lit) for e in v26.labels),'mirror values')
    matrix=[[cleared(t,[22]) for t in line] for line in
            ((t24['direct'],cross_terms),(rev,t24['other']))]
    check(matrix==[[0,1],[1,1]],'singular example')
    high['matrix22']=matrix
    check(quotient(t24['direct'],[28,28,38,38])==DELTA,'cubic factor')
    check(quotient(t16['direct'],[15,15,26,26])==DELTA,'small cubic factor')
    check(quotient(t16['other'],[15,15,24])=={(0,0,0)},'alternate digon')
    # The two alphabets coincide after pinning. The edge multiplicities differ.
    s16=coordinates(u16,u16)[1]
    s26=coordinates(v26,w26)[1]
    check(set(s16.values())==set(s26.values())=={1,2,3,4,6},'different alphabets')
    check(low['start']['coefficient_table']==cross['coefficient_table']==[(1,1),(3,2)],'weights')
    transfer=[]
    for val in (1,2,3,4,6):
        l=[e for e,v in sorted(s16.items()) if v==val]
        r=[e for e,v in sorted(s26.items()) if v==val]
        answer={cleared(t16['start'],[15,e]) for e in l}
        new={cleared(cross_terms,[e]) for e in r}
        check(answer==new and len(new)==1,'grounded transfer')
        transfer.append([val,l,r,next(iter(answer))])
    for i,frame in [(16,low),(24,high)]:
        # The figure reorders the vertices on concentric polygons.
        g=dual(belts(4,i//8))
        check(Counter(g)==Counter(map(tuple,src['n'+str(i)]['net'])),'wrong figure')
        frame['figure']=g
    check(Counter(cross['rows'])=={1:6,2:6,3:4,4:8,6:4},'crossed factors')
    check(low['start']['rows']==[1,3,4,2,6,6,2]*2,'small factors')
    check(high['direct']['rows']==[3,1,17,8,6,2,16,25,10,7,13,4,8,8]*2,
          'first 26 factors')
    check(high['other']['rows']==[18,14,10,3,1,28,4,7,31,2,16,1,8,16]*2,
          'second 26 factors')
    return dict(n16=low,n24=high,transfer=transfer)

def for_browsing(info):
    result={}
    for name in ['n16','n24']:
        row=info[name]
        result[name]=dict(g=row['figure'],pairs=row['survey']['tests'],
             n=row['start']['states'],pr=row['start']['one_pairs'],
             reserve=row['start']['reserves'],default=row['join'][2::2])
    for name in ['direct','mixed','other']:
        row=info['n24'][name]
        result[name]=dict(total=row['states'],points=[e for e, in row['one_pairs']])
    result['transfer']=info['transfer']
    return (json.dumps(result,separators=(',',':'))).encode()

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    options=parser.parse_args()
    info=main()
    data=(json.dumps(info,separators=(',',':'))+'\n').encode()
    file=HERE/'future.json'
    html=HERE.parent/'future.html'
    start=b'<script type="application/json" id="evidence">'
    before,tail=html.read_bytes().split(start)
    current,after=tail.split(b'</script>',1)
    if options.write:
        file.write_bytes(data)
        html.write_bytes(before+start+for_browsing(info)+b'</script>'+after)
    check(file.read_bytes()==data,'stored result differs')
    check(html.read_bytes()==before+start+for_browsing(info)+b'</script>'+after,'figure data')
    for tag in ['n16','n24']:
        x=info[tag]
        print(tag,x['survey']['count'],x['survey']['groups'])
        for k,r in x.items():
            if isinstance(r,dict) and 'one_pairs' in r:
                print(k,r['states'],r['D'],r['J'],len(r['codes']),len(r['one_pairs']),r['checks'])
    print('PASS two budgets, anchor swaps, all two-edge tests, future signatures and exact cubic')
