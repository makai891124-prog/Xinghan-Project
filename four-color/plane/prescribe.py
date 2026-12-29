"""Exact certificates on two maps. No colouring is supplied.

The coefficient is computed in two ways. One uses a squarefree product,
one uses signed subset sums in the group of residual rows. The second also
constructs the signs by keeping the next coefficient nonzero.
"""
from collections import defaultdict
from itertools import product as choices
from mesh import read, require
from pin_example import coordinates, evaluate, read_colour

TWELVE = read("bcdef,afghc,abhid,acije,adjkf,aekgb,bfklh,bglic,chljd,dilke,ejlgf,gkjih")
# The 27th label is '{', the ASCII character after z. Coordinates in the
# printed output are zero-based integers to avoid any ambiguity.
TWENTY_SEVEN = read("bcdef,afghijc,abjkd,ackle,adlmf,aemnogb,bfopqrh,bgrsti,bhtuj,"
                    "biuvkc,cjvld,dkvme,elvnf,fmvwxyo,fnypg,goyzq,gpz{r,gq{sh,"
                    "hr{xwt,hswui,itwvj,juwnmlk,nvutsx,nws{zy,nxzpo,pyx{q,qzxsr")
SMALL = (0, 6, 8)
FIRST = (0, 6, 9, 11, 13, 18, 25)
SECOND = (0, 6, 8, 10, 12, 22, 24, 26)


def minors(cols, r):
    """Multiply the first r linear forms twice each, modulo x_i^2 and 3."""
    coeff = {0: 1}
    for row in range(r):
        terms = [(1 << j, col[row] % 3) for j, col in enumerate(cols) if col[row] % 3]
        for _ in range(2):
            nxt = defaultdict(int)
            for m, value in coeff.items():
                for bit, v in terms:
                    if not m & bit:
                        nxt[m | bit] += value * v
            coeff = {m: v % 3 for m, v in nxt.items() if v % 3}
    return coeff


def add(a, b, factor):
    return tuple((x + factor * y) % 3 for x, y in zip(a, b, strict=True))


def signed_tables(cols, selected, r):
    """Coefficient at state y is a weighted sum over the remaining signs.
    Weight +1 for a -1 decision, weight -1 for a +1 decision.
    """
    tables = [{(0,) * r: 1}]
    for j in reversed(selected):
        nxt = defaultdict(int)
        for residue, value in tables[-1].items():
            nxt[add(residue, cols[j], -1)] += value
            nxt[add(residue, cols[j], 1)] -= value
        tables.append({m: v % 3 for m, v in nxt.items() if v % 3})
    return tables[::-1]


def recover(cols, selected, tables, fixed, target):
    todo = target
    choice = [None] * len(cols)
    for j, s in fixed.items():
        choice[j] = s
        todo = add(todo, cols[j], -s)
    for i, j in enumerate(selected):
        require(tables[i].get(todo), "lost nonzero coefficient")
        # The two children have nonzero difference. At least one works.
        for s in (-1, 1):
            new = add(todo, cols[j], -s)
            if tables[i + 1].get(new):
                todo = new
                choice[j] = s
                break
    require(not any(todo) and set(choice) <= {-1, 1})
    return choice


def prep(g, b):
    cols, _, _ = coordinates(g, b)
    require(all(sum(c) % 3 == 0 for c in cols))
    r = len(b) - 1
    coeff = minors(cols, r)
    print("pins", b, "controls", len(cols), "nonzero top minors", len(coeff))
    return [c[:-1] for c in cols], coeff


def demo(g, b, expected):
    cols, coeff = prep(g, b)
    r = len(b) - 1
    require(len(coeff) == expected)
    m = min(coeff)
    chosen = [i for i in range(len(cols)) if (m >> i) & 1]
    require(len(chosen) == 2 * r)
    tables = signed_tables(cols, chosen, r)
    # Lean tests each row by (x + 1)(x + 2). This is -1 times the indicator
    # of x = 0, so the signed table has an extra factor of (-1)^r.
    require(len(tables[0]) == 3 ** r)
    require(set(tables[0].values()) == {((-1) ** r * coeff[m]) % 3})
    print("  chosen", chosen, "per mod 3", coeff[m], "signed targets", len(tables[0]))
    # A third computation directly probes the selected columns from the row side.
    sight = []
    for y in choices((0, 1, 2), repeat=r):
        sign = 1
        for i in chosen:
            x = sum(a * b for a, b in zip(y, cols[i], strict=True)) % 3
            if x == 0:
                break
            sign *= 1 if x == 1 else -1
        else:
            sight.append((y, sign))
    require(sum(v for _, v in sight) % 3 == coeff[m])
    require(len(sight) == 2 and sight[0][0] == tuple(-v % 3 for v in sight[1][0]))
    print("  dual pair", sight)
    frozen = [i for i in range(len(cols)) if i not in chosen]
    print("  checking", 2 ** len(frozen), "outside presets")
    for preset in choices((1, -1), repeat=len(frozen)):
        fixed = dict(zip(frozen, preset, strict=True))
        choice = recover(cols, chosen, tables, fixed, (0,) * r)
        require(all(choice[i] == fixed[i] for i in fixed))
        totals, flux = evaluate(g, b, choice)
        require(all(v % 3 == 0 for v in totals))
        colours = read_colour(g, b, flux)
        if len(set(preset)) <= 1:
            print("  preset", preset, "signs", "".join("+" if s == 1 else "-" for s in choice))
            print("  balances", totals, "colouring", colours)


def no_zero(cols, r):
    # Unsigned reachability for a fixed pin set. No cancellation is used.
    possible = {(0,) * r}
    for c in cols:
        possible = {add(x, c, s) for x in possible for s in (-1, 1)}
    require((0,) * r not in possible)
    print("  attainable targets", len(possible), "zero absent")


if __name__ == "__main__":
    demo(TWELVE, SMALL, 3)
    a, first = prep(TWENTY_SEVEN, FIRST)
    require(not first)
    no_zero(a, len(FIRST) - 1)
    demo(TWENTY_SEVEN, SECOND, 811)
