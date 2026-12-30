"""Three exact counts on a small triangulation. Only standard Python modules."""
from collections import Counter
from functools import cache
from itertools import product
from mesh import read, require

# Apex in slot 0, ends in slots 1 and 3. The four neighbours of 0
# are 1, 2, 3, 4 in that cyclic order.
G = read("bcde,aefgc,abghd,ache,adhfb,behg,bfhc,cgfed")
N = len(G)
EDGES = [(i, j) for i, row in enumerate(G) for j in row if i < j]
BLACK, WHITE, RED, BLUE = range(4)


@cache
def signed(position, partition):
    """Combine identical partitions in the signed edge subset sum.

    Partitions are tuples of least representatives. We combine signs
    without using colour information. A zero coefficient can be dropped.
    """
    if position == len(EDGES):
        return {partition: 1} if partition[1] == partition[3] else {}
    i, j = EDGES[position]
    u, v = sorted((partition[i], partition[j]))
    if u == v:
        return {}
    join = tuple(u if k == v else k for k in partition)
    result = Counter(signed(position + 1, partition))
    result.subtract(signed(position + 1, join))
    return {p: x for p, x in result.items() if x}


def total(mark, coefficients):
    """Both ends are pinned white. The connectedness filter carries the sign."""
    allowed = [15] * N
    allowed[0] = 1 << BLACK
    allowed[1] = allowed[3] = 1 << WHITE
    for v in G[0]:
        allowed[v] &= 9 if v in mark else 6  # black/blue or white/red
    answer = 0
    for partition, sign in coefficients.items():
        lists = [15] * N
        for i, rep in enumerate(partition):
            lists[rep] &= allowed[i]
        for rep in set(partition):
            sign *= lists[rep].bit_count()
        answer += sign
    return answer


def connected(row):
    todo, seen = [1], {1}
    for v in todo:
        for j in G[v]:
            if row[j] in (WHITE, RED) and j not in seen:
                seen.add(j)
                todo.append(j)
    return 3 in seen


def direct():
    yes, no, white, red = Counter(), Counter(), Counter(), Counter()
    for v, w, *z in product(range(4), repeat=6):
        row = [BLACK, v, w, WHITE, *z]
        if v not in (WHITE, RED) or any(row[i] == row[j] for i, j in EDGES):
            continue
        mark = tuple(i for i in G[0] if row[i] == BLUE)
        (white if v == WHITE else red)[mark] += 1
        (yes if connected(row) else no)[mark] += 1 if v == WHITE else -1
    return yes, no, white, red


if __name__ == "__main__":
    coefficients = signed(0, tuple(range(N)))
    yes, no, white, red = direct()
    require(not any(no.values()))
    result = {}
    print("blue sites | white | red | linked difference | signed edge sum")
    for m in [(), (2,), (4,), (2, 4)]:
        value = total(m, coefficients)
        require(yes[m] == white[m] - red[m] == value)
        result[m] = value
        print(m, white[m], red[m], yes[m], value, sep=" | ")
    require(result == {(): 0, (2,): 1, (4,): 1, (2, 4): -2})
    print("pooled difference", sum(result.values()))
