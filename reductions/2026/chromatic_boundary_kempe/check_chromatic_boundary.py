"""星汉计划 · 树的连通边界多项式、等分印记反演与双色交替环配对复算脚本。
Python 3.10+, stdlib only.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
import itertools


def canonical_tree_code(n: int, edges: list[tuple[int, int]]) -> tuple:
    """AHU 树同构规范编码（无根树中心典范括号序列）。"""
    if n == 1:
        return (0,)
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    rem = set(range(n))
    deg = {u: len(adj[u]) for u in range(n)}
    while len(rem) > 2:
        leaves = [u for u in rem if deg[u] <= 1]
        for u in leaves:
            rem.remove(u)
            for w in adj[u]:
                if w in rem:
                    deg[w] -= 1

    def rooted_code(u: int, parent: int) -> tuple:
        child_codes = sorted(rooted_code(w, u) for w in adj[u] if w != parent)
        return tuple(child_codes)

    centers = sorted(rem)
    return min(rooted_code(c, -1) for c in centers)


def prufer_to_tree(seq: tuple[int, ...]) -> list[tuple[int, int]]:
    """由长度 n-2 的 Prüfer 序列生成 n 阶标号树边集。"""
    n = len(seq) + 2
    deg = [1] * n
    for x in seq:
        deg[x] += 1
    edges: list[tuple[int, int]] = []
    for x in seq:
        for v in range(n):
            if deg[v] == 1:
                edges.append((min(x, v), max(x, v)))
                deg[x] -= 1
                deg[v] -= 1
                break
    u, v = [i for i in range(n) if deg[i] == 1]
    edges.append((min(u, v), max(u, v)))
    return edges


def enumerate_unlabelled_trees(max_n: int = 8) -> dict[int, list[list[tuple[int, int]]]]:
    """枚举 2 <= n <= max_n 的全部非同构无标号树（OEIS A000055: 1, 1, 2, 3, 6, 11, 23）。"""
    by_n: dict[int, list[list[tuple[int, int]]]] = {}
    for n in range(2, max_n + 1):
        seen: dict[tuple, list[tuple[int, int]]] = {}
        if n == 2:
            seen[canonical_tree_code(2, [(0, 1)])] = [(0, 1)]
        else:
            # 固定最后一个位置为 0 可减少 n 倍枚举而仍覆盖全部无标号树（n >= 3 时恒有叶子邻接点重标为 0）
            for prefix in itertools.product(range(n), repeat=n - 3):
                seq = prefix + (0,)
                edges = prufer_to_tree(seq)
                code = canonical_tree_code(n, edges)
                if code not in seen:
                    seen[code] = edges
        by_n[n] = [seen[k] for k in sorted(seen)]
    return by_n


def connected_boundary_poly(n: int, edges: list[tuple[int, int]], keep_mask: int | None = None) -> tuple[Fraction, ...]:
    """计算诱导图 G[V'] 在边界权重 Y = 2/3 下的连通子集边界多项式 connectedA(G[V'])(X)。"""
    if keep_mask is None:
        keep_mask = (1 << n) - 1
    verts = [v for v in range(n) if (keep_mask >> v) & 1]
    adj = {v: 0 for v in verts}
    active_edges: list[tuple[int, int]] = []
    for u, v in edges:
        if ((keep_mask >> u) & 1) and ((keep_mask >> v) & 1):
            adj[u] |= 1 << v
            adj[v] |= 1 << u
            active_edges.append((u, v))

    m = len(verts)
    coeffs = [Fraction(0)] * (m + 1)
    base = Fraction(2, 3)

    for r in range(1, m + 1):
        for sub in itertools.combinations(verts, r):
            sub_mask = 0
            for v in sub:
                sub_mask |= 1 << v
            # BFS 检查诱导连通性
            start = sub[0]
            vis = 1 << start
            stack = [start]
            while stack:
                cur = stack.pop()
                nxt = adj[cur] & sub_mask & ~vis
                while nxt:
                    lsb = nxt & -nxt
                    w = lsb.bit_length() - 1
                    vis |= lsb
                    stack.append(w)
                    nxt ^= lsb
            if vis != sub_mask:
                continue
            # 统计跨边界边数 |frontier(G[V'], C)|
            frontier_cnt = 0
            for u, v in active_edges:
                in_u = (sub_mask >> u) & 1
                in_v = (sub_mask >> v) & 1
                if in_u != in_v:
                    frontier_cnt += 1
            coeffs[r] += base ** frontier_cnt
    return tuple(coeffs)


def subforest_profile(n: int, edges: list[tuple[int, int]]) -> tuple[tuple[tuple[int, ...], int], ...]:
    """计算树的全部 2^(n-1) 个生成子森林连通分量大小多重集计数（与普通色对称函数等价）。"""
    counts: Counter[tuple[int, ...]] = Counter()
    m = len(edges)
    for mask in range(1 << m):
        adj = [0] * n
        for idx in range(m):
            if (mask >> idx) & 1:
                u, v = edges[idx]
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        seen = 0
        comp_sizes: list[int] = []
        for v in range(n):
            if not ((seen >> v) & 1):
                vis = 1 << v
                stack = [v]
                while stack:
                    cur = stack.pop()
                    nxt = adj[cur] & ~vis
                    while nxt:
                        lsb = nxt & -nxt
                        w = lsb.bit_length() - 1
                        vis |= lsb
                        stack.append(w)
                        nxt ^= lsb
                seen |= vis
                comp_sizes.append(vis.bit_count())
        counts[tuple(sorted(comp_sizes))] += 1
    return tuple(sorted(counts.items()))


def subdivide_tree(n: int, edges: list[tuple[int, int]], b: int) -> tuple[int, list[tuple[int, int]]]:
    """构造树 G 的等 b 细分树 T（阶数 b*(n-1) + 1）。"""
    nxt = n
    new_edges: list[tuple[int, int]] = []
    for u, v in edges:
        prev = u
        for _ in range(b - 1):
            new_edges.append((prev, nxt))
            prev = nxt
            nxt += 1
        new_edges.append((prev, v))
    return nxt, new_edges


def stamp_partition(b: int, j: int, part: tuple[int, ...]) -> tuple[int, ...]:
    """等 b 细分印记映射：取走一个分量 j 变为 b*(j-1)+1，其余分量 s 变为 b*s。"""
    lst = list(part)
    lst.remove(j)
    stamped = [b * (j - 1) + 1] + [b * s for s in lst]
    return tuple(sorted(stamped))


def verify_leaf_cards_and_subdivisions() -> None:
    expected_a000055 = {2: 1, 3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23}
    trees_by_n = enumerate_unlabelled_trees(7)
    # 对 n = 8 用度数受控生成补齐 23 棵无标号树：由 n = 7 的 11 棵树逐点挂叶即可 100% 覆盖 n = 8！
    seen8: dict[tuple, list[tuple[int, int]]] = {}
    for e7 in trees_by_n[7]:
        for attach in range(7):
            e8 = e7 + [(attach, 7)]
            code = canonical_tree_code(8, e8)
            if code not in seen8:
                seen8[code] = e8
    trees_by_n[8] = [seen8[k] for k in sorted(seen8)]

    for n, exp_cnt in expected_a000055.items():
        assert len(trees_by_n[n]) == exp_cnt, f"n={n}: expected {exp_cnt} trees, got {len(trees_by_n[n])}"

    total_trees = 0
    total_leaf_orbits = 0
    for n in range(2, 9):
        trees = trees_by_n[n]
        total_trees += len(trees)
        # 检验1：同阶非同构树的生成子森林剖面两两不同、全树 2/3 连通边界多项式两两不同，
        # 且“同色对称多项式 + 单叶删除连通边界多项式”二元组零跨树碰撞（精确对应归约第三定理）！
        profiles = set()
        whole_boundary_polys = set()
        joint_leaf_pairs: set[tuple] = set()
        for edges in trees:
            prof = subforest_profile(n, edges)
            assert prof not in profiles, f"n={n}: subforest profile collision!"
            profiles.add(prof)
            wb = connected_boundary_poly(n, edges)
            assert wb not in whole_boundary_polys, f"n={n}: whole-tree connectedA collision!"
            whole_boundary_polys.add(wb)
            deg = [0] * n
            for u, v in edges:
                deg[u] += 1
                deg[v] += 1
            cards: set[tuple[Fraction, ...]] = set()
            for v in range(n):
                if deg[v] == 1:
                    keep = ((1 << n) - 1) ^ (1 << v)
                    cards.add(connected_boundary_poly(n, edges, keep))
            assert cards, f"n={n}: tree has no leaf!"
            total_leaf_orbits += len(cards)
            for cpoly in cards:
                pair = (prof, cpoly)
                assert pair not in joint_leaf_pairs, f"n={n}: cross-tree (CSF, leafCard) collision!"
                joint_leaf_pairs.add(pair)

    # 检验2：等 b 细分印记系数反演恒等式 count_G(l) * mult(j, l) == count_T(stamp(b, j, l))
    for b in (2, 3):
        for edges_g in trees_by_n[4] + trees_by_n[5]:
            r = max(max(u, v) for u, v in edges_g) + 1
            prof_g = dict(subforest_profile(r, edges_g))
            nt, edges_t = subdivide_tree(r, edges_g, b)
            prof_t = dict(subforest_profile(nt, edges_t))
            for part, cnt_g in prof_g.items():
                for j in set(part):
                    mult_j = part.count(j)
                    st = stamp_partition(b, j, part)
                    cnt_t = prof_t.get(st, 0)
                    assert cnt_g * mult_j == cnt_t, (
                        f"Stamp inversion mismatch for b={b}, l={part}, j={j}: "
                        f"{cnt_g}*{mult_j} != {cnt_t}"
                    )

    print(
        f"[OK] 2..8 阶全部 {total_trees} 棵无标号树（{total_leaf_orbits} 类单叶轨道）"
        " 连通子集 2/3 边界多项式零跨树碰撞，且 b=2,3 等分印记反演精确吻合。"
    )


def build_kotzig_prime_p1f(p: int) -> list[list[int]]:
    """对奇素数 p 构造 K_{p+1}（顶点 0..p-1 与无穷远点 p）的循环完美一因子分解（Kotzig 1963）。"""
    n = p + 1
    factors: list[list[int]] = []
    for shift in range(p):
        mate = [-1] * n
        mate[shift] = p
        mate[p] = shift
        for k in range(1, (p + 1) // 2):
            u = (shift + k) % p
            v = (shift - k) % p
            mate[u] = v
            mate[v] = u
        factors.append(mate)
    return factors


def verify_kempe_single_cycle_p1f() -> None:
    """验证双色 Kempe 交替单圈连通性蕴含全图边集唯一划分（K_4, K_6, K_8, K_12, K_14）。"""
    for p in (3, 5, 7, 11, 13):
        n = p + 1
        factors = build_kotzig_prime_p1f(p)
        assert len(factors) == n - 1
        # 1. 每行是无不动点对合
        for i, f in enumerate(factors):
            for x in range(n):
                y = f[x]
                assert 0 <= y < n and y != x and f[y] == x, f"Invalid involution at row {i}"
        # 2. 任意两不同行的交替双色轨道遍历全部 n 个顶点（单一哈密顿圈）
        for i in range(n - 1):
            for j in range(i + 1, n - 1):
                vis = 0
                cur = 0
                for step in range(n):
                    vis |= 1 << cur
                    cur = factors[i][cur] if (step % 2 == 0) else factors[j][cur]
                assert cur == 0 and vis == (1 << n) - 1, f"Non-Hamiltonian pair ({i}, {j}) for K_{n}"
        # 3. 验证由无不动点对合 + 双色连通性自动导出的定理结论：每条无序边恰出现于唯一一行
        for x in range(n):
            for y in range(x + 1, n):
                hits = [i for i in range(n - 1) if factors[i][x] == y]
                assert len(hits) == 1, f"Edge ({x}, {y}) covered {len(hits)} times in K_{n}"

    print("[OK] K_4, K_6, K_8, K_12, K_14 双色 Kempe 交替哈密顿单圈连通性与边集唯一划分复核通过。")


def main() -> None:
    verify_leaf_cards_and_subdivisions()
    verify_kempe_single_cycle_p1f()


if __name__ == "__main__":
    main()
