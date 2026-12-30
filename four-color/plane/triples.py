"""Check six two-colour scores against three consecutive integer readings.

This calculation is a test on explicit movies, not a premise of a Lean proof.
The examples are colourable. In particular the paths connecting two singleton
rim colours may be absent. Report these exceptions separately.
"""
from mesh import require
from relay import movie, patch, verify
from shade import counts


def components(data, row, pair):
    graph = data["graph"]
    pending = {i for i, c in enumerate(row) if c in pair and i != data["hole"]}
    while pending:
        stack = [pending.pop()]
        found = set(stack)
        while stack:
            v = stack.pop()
            for j in graph[v]:
                if j in pending:
                    found.add(j)
                    stack.append(j)
                    pending.remove(j)
        yield found


def readings(a, b, c):
    return {(0, 1): 5-b-c, (2, 3): 1+b+c,
            (0, 3): 5-a-b, (1, 2): 1+a+b,
            (0, 2): 4-a-c, (1, 3): a+c}


def report(data, base):
    verify(data, base)
    n = len(data["graph"]) - 1
    rim = set(data["rim"])
    rows = data["hues"]
    checks = [counts(data, row) for row in rows]
    offsets = [n-3-vol[2] for _, vol in checks]
    print(n+1, "vertices. Offsets:", *offsets)
    caps = {(0, 1): 2, (0, 3): 2, (1, 2): 1, (2, 3): 1, (0, 2): 1, (1, 3): 1}
    clear = loose = separated = 0
    for t, (e, _) in enumerate(checks):
        s = offsets[t-1], offsets[t], offsets[(t+1) % 20]
        require(readings(*s) == {ij: 2*k for ij, k in e.items()})
        free, apart = {}, []
        for ij, limit in caps.items():
            groups = list(components(data, rows[t], ij))
            count = sum(group.isdisjoint(rim) for group in groups)
            anchored = len(groups)-count
            if anchored > limit:
                require(ij in ((1, 2), (2, 3)))
                apart.append(ij)
            require(count >= e[ij]-max(limit, anchored))
            if count:
                free[ij] = count
        predicted = [ij for ij, limit in caps.items() if e[ij] > limit]
        require(all(ij in free or ij in apart for ij in predicted))
        if not predicted:
            require(s == (1, 0, 1))
            clear += 1
            loose += bool(free)
        separated += bool(apart)
        print(t, "suggested", predicted, "actual", free, "separated", apart)
    print("No indication", clear, "of which switches present", loose, "separated", separated)


if __name__ == "__main__":
    first = movie()
    report(first, first)
    report(patch(first), first)
    print("PASS: all 240 pair readings recovered.")
