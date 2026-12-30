"""A proper twenty-step orbit with a persistent five-fold centre (stdlib).

The input is a rotation system produced by plantri 5.8, and twenty colour
rows. Vertex 16 is omitted throughout the movie. This is a witness for
the weakened hypotheses only. No search or proof files are needed.
"""
from mesh import check, read, require, validate

ADJ = ("bcdef,afghijc,abjkd,ackle,adlmf,aemngb,bfnoh,bgopi,bhpqrj,birskc,"
       "cjsld,dksme,elstunf,fmuog,gnuvph,hovqi,ipvtr,iqtsj,jrtmlk,msrqvu,"
       "mtvon,outqp")
X = 16
WHOLE = "2010312312320302031213"
ROWS = (
    "0123232303101012012320", "3012121232303031001210",
    "2301310121202320003103", "1230230310131210032032",
    "0123123203023103021021", "0312312102312032010310",
    "0231231031201021003230", "3120120323130310002123",
    "2313010212023230031012", "1232303101012123023031",
    "0121232303031012012320", "3010121232323031001210",
    "2303010121212320003103", "1232030310131210032032",
    "3121023203023103021021", "2310312102312032010310",
    "1203231031201021003230", "3102120323130310002123",
    "2301010212323230031012", "1230303101212123023031",
)


def movie():
    g = read(ADJ)
    n = len(g)
    validate(g, list(map(int, WHOLE)))
    p = g[X][-1:] + g[X][:-1]
    require(p == [17, 8, 15, 21, 19])
    outer = []
    for i, v in enumerate(p):
        y, = set(g[v]).intersection(g[p[(i + 1) % 5]]) - {X}
        outer.append(y)
    require(outer == [9, 7, 14, 20, 18])
    edges = [(i, j) for i, row in enumerate(g) for j in row if i < j and X not in (i, j)]
    faces = [f for f in check(g) if X not in f]
    require((n, len(edges), len(faces)) == (22, 55, 35))
    require(len(ROWS) == 20 and all(set(r) <= set("0123") and len(r) == n for r in ROWS))
    hues = [list(map(int, r)) for r in ROWS]
    active = [v for v in range(n) if v != X]
    changes = []
    for t, row in enumerate(hues):
        nxt = hues[(t + 1) % 20]
        later = hues[(t + 10) % 20]
        require(all(row[a] != row[b] for a, b in edges))
        require(all((row[v] == 2) == (nxt[v] == 1) and
                    (row[v] == 3) == (nxt[v] == 2) for v in active))
        for i in range(5):
            j = (i - 2*t) % 5
            require(row[p[i]] == int("10203"[j]))
            sign = int("10001"[i]) ^ (t % 2)
            require(row[outer[i]] == int(("23120", "31312")[sign][j]))
        changed = [v for v in active if (row[v] == 2) != (later[v] == 2)]
        require(bool(changed) == (t % 2 == 1))
        if changed:
            require(changed == [v for v in active if row[v] != later[v]])
            require(all({row[v], later[v]} == {0, 2} for v in changed))
        changes.append(changed)
    require(set.intersection(*(set(changes[t]) for t in range(1, 10, 2))) == {3})
    wheel = [[v for v in changes[t] if v != 3] for t in range(1, 10, 2)]
    require(wheel == [[11], [4], [0], [2], [10]])
    require([v for v, in wheel] == g[3][3:] + g[3][:3])
    marks = [[j for j in range(5) if hues[2*j][v] == 2] for v in range(n)]
    require([v for v in active if not marks[v]] == [3])
    require({tuple(marks[v]) for v in g[3]} ==
            {tuple(sorted(((i-1) % 5, (i+1) % 5))) for i in range(5)})
    require("".join(str(row[3]) for row in hues) == "3210"*5)
    require(len({WHOLE[v] for v in p}) == 3)
    return dict(hole=X, rim=p, outer=outer, graph=g, edges=edges, marks=marks,
                changes=changes, whole=list(map(int, WHOLE)), hues=hues)


if __name__ == "__main__":
    data = movie()
    for t in range(1, 10, 2):
        print(t, t+10, data["changes"][t])
    print("PASS. The centre is 3. The full graph has a separate proper four-colouring.")
