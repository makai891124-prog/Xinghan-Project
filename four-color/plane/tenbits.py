"""Check a ten-step movie with a single wrong turn. Python 3.10+, stdlib only.

The sphere was found with plantri 5.8. No generator or classification file
is used for verification. Run python -B tenbits.py from this directory.
"""
from mesh import check, read, require, validate

ADJ = ("bcdef,afghijkc,abkld,aclmne,adnof,aeogb,bfopqh,bgqri,bhrsj,bistuk,"
       "bjuvlc,ckvmd,dlvwxyn,dmypoe,enpgf,gonyq,gpyrh,hqysi,iryxtj,jsxwu,"
       "jtwvk,kuwml,mvutx,mwtsy,mxsrqpn")
WHOLE = "1020321231312102312020130"
X = 4
BITS = (
    "1100000100011011101010100",
    "1010001101010101011001110",
    "0010011011101100110101010",
    "0101010010101001101100100",
    "0111000101000011001001101",
    "1010001101101010010101001",
    "1100001000111100111100100",
    "0110010101010101101001110",
    "0011011111100001000101011",
    "0101001010101010101110001",
)


def movie():
    graph = read(ADJ)
    n = len(graph)
    validate(graph, list(map(int, WHOLE)))
    rim = graph[X][1:] + graph[X][:1]
    require(rim == [3, 13, 14, 5, 0])
    outer = []
    for i, v in enumerate(rim):
        joint, = set(graph[v]).intersection(graph[rim[(i + 1) % 5]]) - {X}
        outer.append(joint)
    require(outer == [12, 15, 6, 1, 2])
    edges = [(i, j) for i, row in enumerate(graph) for j in row
             if i < j and X not in (i, j)]
    cells = [f for f in check(graph) if X not in f]
    require((n, len(edges), len(cells)) == (25, 64, 41))
    require(len(BITS) == 10 and all(set(b) <= set("01") and len(b) == n for b in BITS))
    active = [i for i in range(n) if i != X]
    bits = [list(map(int, b)) for b in BITS]
    hues = [[2 * s + (s ^ bits[t-1][v]) for v, s in enumerate(row)]
            for t, row in enumerate(bits)]
    ties = [set(e for e in edges if row[e[0]] == row[e[1]]) for row in bits]
    records = []
    for t, row in enumerate(hues):
        k = (t + 1) % 10
        require(not ties[t].intersection(ties[k]))
        require(all(row[a] != row[b] for a, b in edges))
        for i in range(5):
            j = (i - 2*t) % 5
            require(row[rim[i]] == int("10203"[j]))
            require(row[outer[i]] == int(("23120", "31312")[t % 2][j]))
        shared = sorted(ties[t] & ties[(t+2) % 10] & ties[(t+4) % 10])
        require(shared and all(e not in ties[k] | ties[(t+3) % 10] for e in shared))
        bad = [v for v in active if bits[t][v] and bits[t-1][v] == bits[k][v]]
        illegal = [v for v in active if ((row[v] == 2) != (hues[k][v] == 1)
                   or (row[v] == 3) != (hues[k][v] == 2))]
        require(illegal == bad)
        repair = hues[k].copy()
        for v in bad:
            require(repair[v] in (1, 2))
            repair[v] = 3 - repair[v]
        require(all(repair[a] != repair[b] for a, b in edges))
        require(all(repair[v] == hues[k][v] for v in rim + outer))
        require(all((row[v] == 2) == (repair[v] == 1)
                    and (row[v] == 3) == (repair[v] == 2) for v in active))
        records.append(dict(shared=shared, bad=bad, next_fixed=repair))
    require([(i, v) for i, r in enumerate(records) for v in r["bad"]] == [(0, 18)])
    require(all(bits[0][v] == 0 for v in graph[18]))
    require(hues[0][18] == 2 and hues[1][18] == 2)
    require(records[0]["next_fixed"][18] == 1)
    require(len({hues[0][v] for v in rim}) == 4)
    require(len({WHOLE[v] for v in rim}) == 3)
    return dict(hole=X, graph=graph, rim=rim, outer=outer, edges=edges,
                bits=bits, hues=hues, whole=list(map(int, WHOLE)), records=records)


if __name__ == "__main__":
    movie_data = movie()
    for i, r in enumerate(movie_data["records"]):
        print("time", i, "alternating edges", len(r["shared"]), "bad vertices", r["bad"])
    print("PASS. The weak loop closes. One local repair restores a single transition.")
    print("The full sphere has its own proper four-colouring.")
