"""Check the short observations, the exact intermediate factors and all final readings."""
from collections import Counter,defaultdict
from itertools import product
from argparse import ArgumentParser

from examples import cases
from foam import check
from check_probe import direct,tait
import mirror as M
import ribbon as R


def words(n):
    dist=Counter()
    for k in range(n+1):
        for w in product(range(3),repeat=k):
            i=M.record(w)
            dist[i]+=1
            x=M.prefixes(w)
            ok=x[-1]==0 and len(set(x))<4
            check(M.accepts(M.ACT[i])==ok,'miss and return')
            check(M.action(w)==M.ACT[i],'direct walk')
            if k:check((2<=i<=7)==(len(set(w))==1),'two routes')
            check(set(M.diag(M.ACT[i]))==({v-1 for v in M.UNIT if v not in x} if not x[-1] else set()),'origins')
    check(len(dist)==17,'missing class')
    check(len({r[8:] for r in M.ASK})==17,'fixed gates')
    paths=Counter()
    for i,word in enumerate(M.WORDS):
        seen=[]
        def ask(q):
            seen.append(q)
            return M.accepts(M.action(word+M.WORDS[q]))
        check(M.adaptive(ask)==i,'tree')
        paths[len(seen)]+=1
        for j,t in enumerate(M.WORDS):
            check(M.JOIN[i][j]==M.record(word+t),'join')
            check(M.ASK[i][j]==M.accepts(M.action(word+t)),'test')
            for k in range(17):
                check(M.JOIN[i][M.JOIN[j][k]]==M.JOIN[M.JOIN[i][j]][k],'associativity')
    check(max(paths)==5 and sum(k*v for k,v in paths.items())==72,'depth and total')
    check(all(M.accepts(M.action((0,0)+u))==M.accepts(M.action((1,1)+u)) for k in (0,1,2)
              for u in product(range(3),repeat=k)),'second step')
    check(not all(M.ASK[2][j]==M.ASK[4][j] for j in range(17)),'third step')
    print('histories',sum(dist.values()),'classes',len(dist),'tree',sorted(paths.items()))


def final(cols,digits):
    ans=0
    for fixed,terms in cols:
        power=fixed+sum(x*y for x,y in zip(terms,digits))
        ans^=1+power%3
    return ans


def examine(g,full):
    cols=list(tait(g))
    counts=Counter()
    for matching in R.all_matchings(g.stars):
        rows=M.arrange(g.stars,matching)
        rows,m,n=M.inspect_rows(rows)
        check(set(m)==set(matching),'same edges')
        compatible=defaultdict(list)
        for col in cols:
            compatible[tuple(col[i] for i in m)].append(col)
        roots=M.roots(rows,False)
        count=0
        bases=set()
        if full:
            bases.update(product(range(3),repeat=len(rows)))
        bases.update((tuple(int(len(r)%2==0) for r in rows),(0,)*len(rows),(1,)*len(rows)))
        for y,c in compatible.items():
            f=dict(zip(m,y))
            expected=1
            for row in rows:
                if len({f[j] for _,j in row})==1:
                    check(len(row)%2==0,'uniform odd cycle')
                    expected*=2
            check(len(c)==expected,'independent extensions')
        for h in sorted(bases):
            base=dict(zip(roots,h))
            preset=tuple(base.get(i,0) for i in range(n))
            check(set(roots).isdisjoint(m),'bad root')
            keys,out,live=M.table(rows,base)
            check(keys==m,'variable order')
            total=0
            for y in product(range(3),repeat=len(m)):
                f=dict(zip(m,y))
                answer=M.conditional(rows,f,base)
                correct=direct(compatible.get(y,()),preset)
                check(answer==correct,'conditional')
                no_miss=all(base[r[0][0]] or len({f[j] for _,j in r})>1 for r in rows)
                check(bool(answer)==(y in compatible and no_miss),'held at representative')
                total+=int(bool(answer))
            check(live==total,'count')
            if all(v or len(r)%2 for r,v in zip(rows,h)):
                check(live==len(compatible),'no loss')
            phases=[(sum(c[e]*d for e,d in base.items()),tuple(c[e] for e in m)) for c in cols]
            for k,y in enumerate(product(range(3),repeat=len(m))):
                check(out[k]==final(phases,y),'post-transform')
            count+=len(out)
        solution=M.solve(g.stars,matching)
        check((solution is not None)==bool(cols),'window completeness')
        if solution is not None:
            check(direct(cols,solution)==1,'output')
            check(all(solution[e]==int(e in M.roots(rows)) for r in rows for e,_ in r),'unchanged')
        counts['matchings']+=1
        counts['with_odd']+=int(any(len(r)%2 for r in rows))
        counts['paired_tables']+=count
    return counts


def five():
    ring=tuple(range(5))
    orders=[ring,(0,2,4,1,3)]
    def ok(y,r):
        return any(M.trace((y[e] for e in r),x)==x for x in M.UNIT)
    alive=[{y for y in product(range(3),repeat=5) if ok(y,t)} for t in orders]
    check(list(map(len,alive))==[30,30] and not alive[0]&alive[1],'Petersen obstruction')
    check(all(M.conditional(M.arrange(*M.sample(5,2)),dict(zip(range(5,10),y)),{})==0
              for y in product(range(3),repeat=5)),'zero table')
    print('two pentagons',len(alive[0]),len(alive[1]),'same order',len(alive[0]&alive[0]),
          'star order',len(alive[0]&alive[1]))


def large():
    g=cases()['dodecahedron']
    s,m=M.sample(10,2)
    rows=M.arrange(s,m)
    keys,out,live=M.table(rows)
    check(live==60 and sum(out)==9180,'dodecahedron')
    cols=list(tait(g))
    anchors=M.roots(rows)
    # Independent sum: precompute phase on two disjoint sets of five variables.
    def half(edges,fixed):
        return [[(sum(c[x] for x in fixed)+sum(a*c[e] for a,e in zip(d,edges)))%3
                 for c in cols] for d in product(range(3),repeat=5)]
    left=half(keys[:5],anchors)
    right=half(keys[5:],[])
    raw=bytearray()
    for l in left:
        for r in right:
            k=0
            for u,v in zip(l,r):k^=1+(u+v)%3
            raw.append(k)
    check(raw==out,'all dodecahedron completions')
    print('dodecahedron',len(rows),'rings',live,'shared assignments',sum(out),'lit of',len(out))


def main(full=False):
    words(10 if full else 7)
    five()
    total=Counter()
    for name,g in cases().items():
        if name in ('circle','loops','dodecahedron'):continue
        a=examine(g,full)
        print(name,dict(a))
        total.update(a)
    if full:large()
    for data in [(((0,2),(0,2)),),(((0,2),(1,3)),),(((0,0),(1,0)),),(((0,2),),)]:
        try:M.inspect_rows(data)
        except ValueError:continue
        raise AssertionError('malformed rings')
    print('PASS',dict(total))


if __name__=='__main__':
    a=ArgumentParser()
    a.add_argument('--full',action='store_true')
    main(a.parse_args().full)
