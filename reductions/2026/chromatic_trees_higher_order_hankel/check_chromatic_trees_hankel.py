"""星汉计划 · 树色高阶 Spray 变分相消、4x4 Hankel 行列式秩盲区与直径 8 三态中心扫描复算脚本。
Python 3.10+, stdlib only.
"""
from __future__ import annotations

from collections import defaultdict
from fractions import Fraction
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent


# ---------------------------------------------------------------------------
# 1. 多元整系数多项式 Z[mu_2, mu_3, ...] (mu_0 = 1, mu_1 = 0) 与任意阶 Spray.probe
# ---------------------------------------------------------------------------

MPoly = dict[tuple[tuple[int, int], ...], int]
ONE_MPOLY: MPoly = {(): 1}


def mpoly_add(a: MPoly, b: MPoly, sign: int = 1) -> MPoly:
    res = dict(a)
    for k, v in b.items():
        nv = res.get(k, 0) + sign * v
        if nv == 0:
            res.pop(k, None)
        else:
            res[k] = nv
    return res


def mon_mul(
    k1: tuple[tuple[int, int], ...],
    k2: tuple[tuple[int, int], ...],
) -> tuple[tuple[int, int], ...]:
    if not k1:
        return k2
    if not k2:
        return k1
    d = dict(k1)
    for var, exp in k2:
        d[var] = d.get(var, 0) + exp
    return tuple(sorted(d.items()))


def mpoly_mul(a: MPoly, b: MPoly) -> MPoly:
    if not a or not b:
        return {}
    res: MPoly = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            km = mon_mul(k1, k2)
            nv = res.get(km, 0) + v1 * v2
            if nv == 0:
                res.pop(km, None)
            else:
                res[km] = nv
    return res


def mpoly_scale(a: MPoly, c: int) -> MPoly:
    if c == 0 or not a:
        return {}
    return {k: c * v for k, v in a.items()}


def mpoly_var(idx: int, exp: int = 1) -> MPoly:
    if exp == 0 or idx == 0:
        return dict(ONE_MPOLY)
    if idx == 1:
        return {}
    return {((idx, exp),): 1}


def mpoly_mul_var(a: MPoly, idx: int) -> MPoly:
    if idx == 0:
        return dict(a)
    if idx == 1 or not a:
        return {}
    vmon = ((idx, 1),)
    return {mon_mul(k, vmon): v for k, v in a.items()}


# R[X][[t]] / (t^(max_t + 1)) 表示为 dict[deg_X, dict[deg_t, MPoly]]
PolyXT = dict[int, dict[int, MPoly]]


def px_const(t_dict: dict[int, MPoly], max_t: int) -> PolyXT:
    c = {dt: p for dt, p in t_dict.items() if dt <= max_t and p}
    return {0: c} if c else {}


def px_V(max_t: int) -> PolyXT:
    res: PolyXT = {0: {0: dict(ONE_MPOLY)}}
    if max_t >= 1:
        res[1] = {1: dict(ONE_MPOLY)}
    return res


def px_X() -> PolyXT:
    return {1: {0: dict(ONE_MPOLY)}}


def px_add(a: PolyXT, b: PolyXT, sign: int = 1) -> PolyXT:
    res: PolyXT = {}
    for dx in set(a.keys()) | set(b.keys()):
        ta, tb = a.get(dx, {}), b.get(dx, {})
        td: dict[int, MPoly] = {}
        for dt in set(ta.keys()) | set(tb.keys()):
            p = mpoly_add(ta.get(dt, {}), tb.get(dt, {}), sign)
            if p:
                td[dt] = p
        if td:
            res[dx] = td
    return res


def px_mul(a: PolyXT, b: PolyXT, max_t: int) -> PolyXT:
    res: PolyXT = {}
    for dx1, t1 in a.items():
        for dx2, t2 in b.items():
            dx = dx1 + dx2
            td = res.setdefault(dx, {})
            for dt1, p1 in t1.items():
                for dt2, p2 in t2.items():
                    dt = dt1 + dt2
                    if dt > max_t:
                        continue
                    prod = mpoly_mul(p1, p2)
                    if prod:
                        cur = mpoly_add(td.get(dt, {}), prod, 1)
                        if cur:
                            td[dt] = cur
                        else:
                            td.pop(dt, None)
    return {dx: td for dx, td in res.items() if td}


def px_mom(a: PolyXT) -> dict[int, MPoly]:
    out: dict[int, MPoly] = {}
    for dx, td in a.items():
        if dx == 1:
            continue
        for dt, p in td.items():
            mp = mpoly_mul_var(p, dx)
            if mp:
                cur = mpoly_add(out.get(dt, {}), mp, 1)
                if cur:
                    out[dt] = cur
                else:
                    out.pop(dt, None)
    return out


def px_center(a: PolyXT, max_t: int) -> PolyXT:
    return px_add(a, px_const(px_mom(a), max_t), sign=-1)


def px_coil(s: PolyXT, k: int, max_t: int) -> PolyXT:
    cur = s
    v_poly = px_V(max_t)
    for _ in range(k):
        cur = px_center(px_mul(v_poly, cur, max_t), max_t)
    return cur


def probe_exact(shape: tuple, max_t: int) -> PolyXT:
    if shape[0] == "fan":
        cur = px_V(max_t)
        x_poly = px_X()
        for arm in shape[1]:
            cur = px_mul(cur, px_coil(x_poly, arm - 1, max_t), max_t)
        return cur
    _, left, right, k = shape
    return px_mul(
        probe_exact(left, max_t),
        px_coil(px_center(probe_exact(right, max_t), max_t), k, max_t),
        max_t,
    )


def spray_exact(shape: tuple, max_t: int) -> dict[int, MPoly]:
    return px_mom(probe_exact(shape, max_t))


def build_six_tree(
    kind: str,
    a_arms: list[int],
    b_arms: list[int],
    c_arms: list[int],
    d_arms: list[int],
    e_arms: list[int],
    f_arms: list[int],
    i: int,
    j: int,
    k: int,
    l: int,
    m: int,
) -> tuple:
    """与 ChromaticTreesHigherOrderHankel.lean 中 Six.tree 严格一致的六枢纽树构造。"""
    a = ("fan", list(a_arms))
    b = ("fan", list(b_arms))
    c = ("fan", list(c_arms))
    q = ("fan", list(d_arms))
    e = ("fan", list(e_arms))
    r = ("fan", list(f_arms))
    if kind == "path6":
        return ("link", ("link", c, ("link", b, ("link", a, r, i), j), k), ("link", q, e, m), l)
    if kind == "longFork":
        return ("link", ("link", ("link", c, ("link", b, ("link", a, r, i), j), k), q, l), e, m)
    if kind == "doubleFork":
        return ("link", ("link", ("link", c, ("link", ("link", b, a, i), r, j), k), q, l), e, m)
    if kind == "symFork":
        return ("link", ("link", ("link", c, ("link", b, a, i), j), ("link", q, r, k), l), e, m)
    if kind == "fourFork":
        return ("link", ("link", ("link", ("link", c, ("link", b, a, i), j), r, k), q, l), e, m)
    if kind == "fiveStar":
        return ("link", ("link", ("link", ("link", ("link", c, a, i), b, j), r, k), q, l), e, m)
    raise ValueError(f"Unknown Topology6: {kind}")


def hankel4_mpoly() -> MPoly:
    """中心化矩 (mu_0 = 1, mu_1 = 0) 下 4x4 Hankel 行列式 det[mu_{i+j}]_{0<=i,j<=3} 展开式。"""
    terms: list[tuple[int, MPoly]] = [
        (-1, mpoly_mul(mpoly_var(2, 3), mpoly_var(6, 1))),
        (2, mpoly_mul(mpoly_mul(mpoly_var(2, 2), mpoly_var(3, 1)), mpoly_var(5, 1))),
        (1, mpoly_mul(mpoly_var(2, 2), mpoly_var(4, 2))),
        (-3, mpoly_mul(mpoly_mul(mpoly_var(2, 1), mpoly_var(3, 2)), mpoly_var(4, 1))),
        (1, mpoly_mul(mpoly_mul(mpoly_var(2, 1), mpoly_var(4, 1)), mpoly_var(6, 1))),
        (-1, mpoly_mul(mpoly_var(2, 1), mpoly_var(5, 2))),
        (1, mpoly_var(3, 4)),
        (-1, mpoly_mul(mpoly_var(3, 2), mpoly_var(6, 1))),
        (2, mpoly_mul(mpoly_mul(mpoly_var(3, 1), mpoly_var(4, 1)), mpoly_var(5, 1))),
        (-1, mpoly_var(4, 3)),
    ]
    acc: MPoly = {}
    for coeff, mon in terms:
        acc = mpoly_add(acc, mpoly_scale(mon, coeff), 1)
    return acc


def verify_higher_order_spray_hierarchy() -> None:
    # 0. n = 21 Proper path6 见证对 (Percolation + Chime 碰撞，但在 [t^0] 自由矩下直接分离！)
    # 脊顺序 F - A - B - C - D - E: [1, 3, 3, 1, 2, 3] vs [3, 3, 2, 1, 3, 1]
    plan_a21 = build_six_tree("path6", [1, 1, 1], [1, 1, 1], [1], [1, 1], [1, 1, 1], [1], 0, 0, 0, 0, 0)
    plan_b21 = build_six_tree("path6", [1, 1, 1], [1, 1], [1], [1, 1, 1], [1], [1, 1, 1], 0, 0, 0, 0, 0)
    d0_plan = mpoly_add(spray_exact(plan_a21, 0).get(0, {}), spray_exact(plan_b21, 0).get(0, {}), -1)
    assert d0_plan != {}, "planProperPath6_15 (n=21) must already separate at [t^0]!"

    # 1. n = 19 子立方同骨架 path6 见证对 (Spin x Percolation 双通道屏障): [t^0] = 0, [t^1] 精确分离
    t19_a = build_six_tree("path6", [1], [1], [1], [2], [1, 3], [1, 2], 0, 1, 0, 0, 0)
    t19_b = build_six_tree("path6", [1], [1], [2], [1], [1, 2], [1, 3], 0, 1, 0, 0, 0)
    s19_a, s19_b = spray_exact(t19_a, 1), spray_exact(t19_b, 1)
    assert mpoly_add(s19_a.get(0, {}), s19_b.get(0, {}), -1) == {}
    expected_19_c1: MPoly = {
        ((2, 2), (5, 1)): 1,
        ((2, 3), (3, 1)): -1,
        ((3, 1), (6, 1)): 1,
        ((3, 3),): -1,
        ((4, 1), (5, 1)): -1,
    }
    assert mpoly_add(s19_a.get(1, {}), s19_b.get(1, {}), -1) == expected_19_c1

    # 2. n = 24 跨骨架 (longFork vs symFork) Grid x Spin 碰撞对 (Pairs 4 & 5): [t^0] = 0, [t^1] 精确分离
    lf24 = build_six_tree("longFork", [2], [1], [1], [2, 2], [2, 2], [1, 2], 1, 0, 0, 1, 1)
    sf24 = build_six_tree("symFork", [2, 2], [1], [], [1, 2], [1, 2], [2, 2], 1, 0, 1, 0, 1)
    slf, ssf = spray_exact(lf24, 1), spray_exact(sf24, 1)
    assert mpoly_add(slf.get(0, {}), ssf.get(0, {}), -1) == {}
    expected_cross24_c1: MPoly = {
        ((2, 2), (3, 2)): 1,
        ((2, 1), (3, 1), (5, 1)): -1,
        ((3, 2), (4, 1)): 1,
    }
    assert mpoly_add(slf.get(1, {}), ssf.get(1, {}), -1) == expected_cross24_c1

    # Pair 5 (n = 24 另一对跨骨架 Grid x Spin 碰撞对): 甚至在零阶 [t^0] 自由矩 Phi_0 下已直接分离！
    lf24_p5 = build_six_tree("longFork", [1, 2], [1], [1], [1, 2, 2], [1, 2, 2], [1, 2], 0, 0, 0, 0, 0)
    sf24_p5 = build_six_tree("symFork", [1, 2, 2], [1], [1], [1, 2], [1, 2], [1, 2, 2], 0, 0, 0, 0, 0)
    assert mpoly_add(spray_exact(lf24_p5, 0).get(0, {}), spray_exact(sf24_p5, 0).get(0, {}), -1) != {}

    # 3. n = 24 三通道 (Spin x Percolation x Grid) 同时全湮灭对 (Pairs 2 & 3): [t^0] = 0, [t^1] 精确分离
    ult_a = build_six_tree("path6", [1], [2], [2, 2], [2, 2], [1, 2], [2, 2], 0, 0, 0, 0, 0)
    ult_b = build_six_tree("path6", [2], [1], [2, 2], [2, 2], [2, 2], [1, 2], 0, 0, 0, 0, 0)
    sult_a, sult_b = spray_exact(ult_a, 1), spray_exact(ult_b, 1)
    assert mpoly_add(sult_a.get(0, {}), sult_b.get(0, {}), -1) == {}
    expected_ult24_c1: MPoly = {
        ((2, 4), (3, 1)): 1,
        ((2, 2), (3, 1), (4, 1)): -3,
        ((2, 1), (3, 3)): 2,
        ((2, 1), (3, 1), (6, 1)): 1,
        ((3, 2), (5, 1)): -2,
        ((3, 1), (4, 2)): 1,
    }
    assert mpoly_add(sult_a.get(1, {}), sult_b.get(1, {}), -1) == expected_ult24_c1

    # Pair 3 (n = 24 另一对 path6 碰撞对，扇叶重数 [3,1,2,3,3,2] vs [3,2,1,3,3,2]): 在零阶 [t^0] 自由矩 Phi_0 下已直接分离！
    p3_a = build_six_tree("path6", [1], [1, 1], [1, 1, 2], [1, 1, 2], [1, 2], [1, 1, 2], 0, 0, 0, 0, 0)
    p3_b = build_six_tree("path6", [1, 1], [1], [1, 1, 2], [1, 1, 2], [1, 1, 2], [1, 2], 0, 0, 0, 0, 0)
    assert mpoly_add(spray_exact(p3_a, 0).get(0, {}), spray_exact(p3_b, 0).get(0, {}), -1) != {}

    # 4. n = 24 四阶 Hankel 相消对 (Pair 1): [t^0] = [t^1] = [t^2] = [t^3] = 0, [t^4] = -3 * det H_4(mu)
    hk_a = build_six_tree("path6", [1], [2], [1], [2], [1, 2], [1, 2], 2, 0, 1, 2, 1)
    hk_b = build_six_tree("path6", [1], [2], [1], [2], [1, 2], [1, 2], 2, 1, 2, 0, 1)
    shk_a, shk_b = spray_exact(hk_a, 4), spray_exact(hk_b, 4)
    for order in (0, 1, 2, 3):
        diff_ord = mpoly_add(shk_a.get(order, {}), shk_b.get(order, {}), -1)
        assert diff_ord == {}, f"Expected [t^{order}] == 0 on syzygyHankelPath6_24, got {diff_ord}"
    diff_t4 = mpoly_add(shk_a.get(4, {}), shk_b.get(4, {}), -1)
    expected_t4 = mpoly_scale(hankel4_mpoly(), -3)
    assert diff_t4 == expected_t4, "Fourth-order [t^4] difference must equal -3 * det(hankelMatrix4 mu)!"

    print(
        "[OK] 高阶 Spray.probe 相消层级核验通过：n=19 与 n=24 四组跨骨架/三通道碰撞在 [t^1] 全部分离，"
        "Pair 1 前三阶 [t^0..t^3] 恒为零且 [t^4] = -3 * det H_4(mu)（10 项单项式逐项吻合）。"
    )


# ---------------------------------------------------------------------------
# 2. 精确有理数 4x4 Hankel 行列式 Vandermonde 分解、3 态盲区与 4 态严格分离
# ---------------------------------------------------------------------------


def det4_fraction(mat: list[list[Fraction]]) -> Fraction:
    """4x4 精确有理数矩阵行列式（Laplace 展开）。"""
    def det3(m3: list[list[Fraction]]) -> Fraction:
        return (
            m3[0][0] * (m3[1][1] * m3[2][2] - m3[1][2] * m3[2][1])
            - m3[0][1] * (m3[1][0] * m3[2][2] - m3[1][2] * m3[2][0])
            + m3[0][2] * (m3[1][0] * m3[2][1] - m3[1][1] * m3[2][0])
        )

    total = Fraction(0)
    for col in range(4):
        minor = [[mat[r][c] for c in range(4) if c != col] for r in range(1, 4)]
        sign = Fraction(1) if col % 2 == 0 else Fraction(-1)
        total += sign * mat[0][col] * det3(minor)
    return total


def eval_mpoly_fraction(poly: MPoly, mu: list[Fraction]) -> Fraction:
    total = Fraction(0)
    for mon, coeff in poly.items():
        term = Fraction(coeff)
        for idx, exp in mon:
            term *= mu[idx] ** exp
        total += term
    return total


def verify_hankel_rank_blindness_and_separation() -> None:
    h4_poly = hankel4_mpoly()

    # 检验 1：任意 4 点测度 Vandermonde 平方恒等式
    test_palettes_4 = [
        (
            [Fraction(1, 4)] * 4,
            [Fraction(-3), Fraction(-1), Fraction(1), Fraction(3)],
        ),
        (
            [Fraction(1, 10), Fraction(2, 10), Fraction(3, 10), Fraction(4, 10)],
            [Fraction(-4), Fraction(-1), Fraction(0), Fraction(2)],
        ),
    ]
    for weights, nodes in test_palettes_4:
        mu = [
            sum(w * (x ** k) for w, x in zip(weights, nodes))
            for k in range(7)
        ]
        hmat = [[mu[i + j] for j in range(4)] for i in range(4)]
        det_val = det4_fraction(hmat)
        vand = weights[0] * weights[1] * weights[2] * weights[3]
        for a in range(4):
            for b in range(a + 1, 4):
                vand *= (nodes[b] - nodes[a]) ** 2
        assert det_val == vand, f"4-point Vandermonde mismatch: {det_val} != {vand}"

    # 检验 2：任意中心化 3 点测度 (mu_0 = 1, mu_1 = 0) 必有 det H_4 = 0，从而 [t^0..t^4] 全灭
    centered_3pt = [
        ([Fraction(1, 6), Fraction(2, 3), Fraction(1, 6)], [Fraction(-2), Fraction(0), Fraction(2)]),
        ([Fraction(3, 10), Fraction(5, 10), Fraction(2, 10)], [Fraction(-3), Fraction(1), Fraction(2)]),
    ]
    for weights, nodes in centered_3pt:
        mu = [sum(w * (x ** k) for w, x in zip(weights, nodes)) for k in range(7)]
        assert mu[0] == Fraction(1) and mu[1] == Fraction(0)
        hmat = [[mu[i + j] for j in range(4)] for i in range(4)]
        assert det4_fraction(hmat) == Fraction(0)
        assert eval_mpoly_fraction(h4_poly, mu) == Fraction(0)

    # 检验 3：均衡 4 点有理测度 x = (-3, -1, 1, 3), w = 1/4 严格给出 det H_4 = 2304, Delta_4 = -6912
    w4 = [Fraction(1, 4)] * 4
    x4 = [Fraction(-3), Fraction(-1), Fraction(1), Fraction(3)]
    mu4 = [sum(w * (x ** k) for w, x in zip(w4, x4)) for k in range(7)]
    assert mu4[0] == Fraction(1) and mu4[1] == Fraction(0)
    det_mu4 = det4_fraction([[mu4[i + j] for j in range(4)] for i in range(4)])
    assert det_mu4 == Fraction(2304)
    assert Fraction(-3) * eval_mpoly_fraction(h4_poly, mu4) == Fraction(-6912)

    print(
        "[OK] 4x4 Hankel 行列式 Vandermonde 平方分解、秩 <= 3 调色板盲区（恒为 0）"
        "及均衡 4 点调色板严格分离（Delta_4 = -6912）复核通过。"
    )


# ---------------------------------------------------------------------------
# 3. 六骨架 32 项自由矩 [t^0] (Phi_0) 穷举核验 (4 <= L <= 15)
# ---------------------------------------------------------------------------

SKELETONS: dict[str, list[tuple[int, int]]] = {
    "fiveStar": [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)],
    "fourFork": [(0, 1), (0, 2), (0, 3), (0, 4), (4, 5)],
    "doubleFork": [(0, 2), (1, 2), (2, 3), (3, 4), (3, 5)],
    "symFork": [(2, 1), (1, 0), (2, 3), (3, 4), (2, 5)],
    "longFork": [(0, 1), (1, 2), (2, 3), (3, 4), (3, 5)],
    "path6": [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)],
}


def verify_six_skeleton_phi0_and_t1() -> None:
    skel_degs: dict[str, tuple[int, ...]] = {}
    skel_parts: dict[str, list[tuple[int, tuple[tuple[int, ...], ...]]]] = {}
    for name, edges in SKELETONS.items():
        deg = [0] * 6
        for u, v in edges:
            deg[u] += 1
            deg[v] += 1
        skel_degs[name] = tuple(deg)
        parts = []
        for mask in range(32):
            parent = list(range(6))

            def find(x: int) -> int:
                while parent[x] != x:
                    parent[x] = parent[parent[x]]
                    x = parent[x]
                return x

            kept = 0
            for b in range(5):
                if (mask >> b) & 1:
                    kept += 1
                    u, v = edges[b]
                    parent[find(v)] = find(u)
            groups: dict[int, list[int]] = defaultdict(list)
            for idx in range(6):
                groups[find(idx)].append(idx)
            sign = -1 if ((5 - kept) % 2 == 1) else 1
            parts.append((sign, tuple(tuple(g) for g in groups.values())))
        skel_parts[name] = parts

    def is_canonical(name: str, w: tuple[int, ...]) -> bool:
        if name == "fiveStar":
            return w[1] <= w[2] <= w[3] <= w[4] <= w[5]
        if name == "fourFork":
            return w[1] <= w[2] <= w[3]
        if name == "doubleFork":
            return w[0] <= w[1] and w[4] <= w[5] and (w[2], w[0], w[1]) <= (w[3], w[4], w[5])
        if name == "symFork":
            return (w[1], w[0]) <= (w[3], w[4])
        if name == "longFork":
            return w[4] <= w[5]
        if name == "path6":
            return w <= w[::-1]
        raise ValueError(name)

    def phi0_poly(name: str, w: tuple[int, ...]) -> tuple[tuple[tuple[int, ...], int], ...]:
        poly: dict[tuple[int, ...], int] = defaultdict(int)
        for sign, comps in skel_parts[name]:
            mon = []
            killed = False
            for g in comps:
                s = sum(w[i] for i in g)
                if s == 1:
                    killed = True
                    break
                if s >= 2:
                    mon.append(s)
            if not killed:
                mon.sort()
                poly[tuple(mon)] += sign
        return tuple(sorted((k, v) for k, v in poly.items() if v != 0))

    def gen_weights(name: str, total_leaves: int):
        degs = skel_degs[name]
        mins = [max(0, 3 - d) for d in degs]
        rem = total_leaves - sum(mins)
        if rem < 0:
            return

        def rec(idx: int, left: int, cur: tuple[int, ...]):
            if idx == 5:
                w = cur + (mins[5] + left,)
                if is_canonical(name, w):
                    yield w
                return
            for add in range(left + 1):
                yield from rec(idx + 1, left - add, cur + (mins[idx] + add,))

        yield from rec(0, rem, ())

    intra_collisions: dict[str, list[list[tuple[int, ...]]]] = defaultdict(list)
    total_configs = 0
    for total_l in range(4, 16):
        for name in SKELETONS:
            degs = skel_degs[name]
            buckets: dict[tuple, list[tuple[int, ...]]] = defaultdict(list)
            for w in gen_weights(name, total_l):
                total_configs += 1
                hub_degs = tuple(sorted(degs[i] + w[i] for i in range(6)))
                buckets[(hub_degs, phi0_poly(name, w))].append(w)
            for ws in buckets.values():
                if len(ws) > 1:
                    intra_collisions[name].append(ws)

    for clean_skel in ("fiveStar", "fourFork", "doubleFork", "symFork"):
        assert len(intra_collisions[clean_skel]) == 0, f"Unexpected intra collision in {clean_skel}!"

    # longFork 与 path6 在 4 <= L <= 15 仅有的极少数同骨架 Phi_0 碰撞对，在单位悬臂单位间隙下至多到二阶 [t^1..t^2] 即 100% 分离！
    assert len(intra_collisions["longFork"]) > 0
    saw_t1_sep = False
    saw_t2_sep = False
    for skel_name in ("longFork", "path6"):
        for ws in intra_collisions[skel_name]:
            assert len(ws) == 2
            w_a, w_b = ws
            # 映射 0->F, 1->A, 2->B, 3->C, 4->D, 5->E 检验单位悬臂单位间隙下 [t^0] == 0 且 ([t^1] != 0 或 [t^2] != 0)
            t_a = build_six_tree(
                skel_name, [1] * w_a[1], [1] * w_a[2], [1] * w_a[3],
                [1] * w_a[4], [1] * w_a[5], [1] * w_a[0], 0, 0, 0, 0, 0,
            )
            t_b = build_six_tree(
                skel_name, [1] * w_b[1], [1] * w_b[2], [1] * w_b[3],
                [1] * w_b[4], [1] * w_b[5], [1] * w_b[0], 0, 0, 0, 0, 0,
            )
            sa2, sb2 = spray_exact(t_a, 2), spray_exact(t_b, 2)
            assert mpoly_add(sa2.get(0, {}), sb2.get(0, {}), -1) == {}
            d1 = mpoly_add(sa2.get(1, {}), sb2.get(1, {}), -1)
            d2 = mpoly_add(sa2.get(2, {}), sb2.get(2, {}), -1)
            assert d1 != {} or d2 != {}, f"Unseparated at [t^1..t^2]: {skel_name} {ws}"
            if d1 != {}:
                saw_t1_sep = True
            else:
                saw_t2_sep = True
    assert saw_t1_sep and saw_t2_sep

    print(
        f"[OK] 4 <= L <= 15 全部 {total_configs} 组规范六枢纽权重核验通过："
        "fiveStar / fourFork / doubleFork / symFork 同骨架 Phi_0 零碰撞，longFork / path6 残余参数对在 [t^1..t^2] 100% 分离。"
    )


# ---------------------------------------------------------------------------
# 4. 直径 8 树二态 (g = 0) vs 三态 (g != 0) centerCore 扫描 (9 <= n <= 16)
# ---------------------------------------------------------------------------


def verify_diameter_eight_center_core() -> None:
    max_n = 16
    max_child_sz = max_n - 5
    children: list[tuple[int, ...]] = [()]
    heights: list[int] = [0]
    by_size: dict[int, list[int]] = defaultdict(list)
    by_size[1].append(0)

    for sz in range(2, max_child_sz + 1):
        def rec_pick(rem: int, max_csz: int, min_cid: int, cur: tuple[int, ...]) -> None:
            if rem == 0:
                tid = len(children)
                children.append(cur)
                heights.append(1 + max(heights[c] for c in cur))
                by_size[sz].append(tid)
                return
            for csz in range(min(rem, max_csz), 0, -1):
                for cid in by_size[csz]:
                    if heights[cid] <= 2:
                        if csz == max_csz and cid < min_cid:
                            continue
                        rec_pick(rem - csz, csz, cid, cur + (cid,))

        rec_pick(sz - 1, sz - 1, 0, ())

    mod = 1000000007

    def precompute_msgs(x: int, v: int, y: int, g: int) -> tuple[int, int, int, list[int], list[int], list[int]]:
        denom = (1 + x + g) % mod
        z = ((y * (1 + v) + g) * pow(denom, mod - 2, mod)) % mod
        m0 = [0] * len(children)
        m1 = [0] * len(children)
        m2 = [0] * len(children)
        m0[0], m1[0], m2[0] = 1, z, 0
        for tid in range(1, len(children)):
            w0, w1, w2 = 1, 1, 1
            for c in children[tid]:
                w0 = (w0 * m0[c]) % mod
                w1 = (w1 * m1[c]) % mod
                w2 = (w2 * m2[c]) % mod
            m0[tid] = (w0 + x * w1 + g * w2) % mod
            m1[tid] = (y * w0 + v * y * w1 + g * w2) % mod
            m2[tid] = (y * w0 + x * w1 - (y + x) * w2) % mod
        return (y, x, g, m0, m1, m2)

    pts_2state = [
        precompute_msgs(3, 5, 7, 0),
        precompute_msgs(11, 13, 17, 0),
        precompute_msgs(19, 23, 29, 0),
        precompute_msgs(31, 37, 41, 0),
    ]
    pts_3state = [
        precompute_msgs(3, 5, 7, 11),
        precompute_msgs(13, 17, 19, 23),
        precompute_msgs(29, 31, 37, 41),
        precompute_msgs(43, 47, 53, 59),
    ]

    total_d8 = 0
    total_2state_colls = 0
    total_3state_colls = 0

    for n in range(9, max_n + 1):
        b2: dict[tuple[int, ...], int] = defaultdict(int)
        b3: dict[tuple[int, ...], int] = defaultdict(int)
        init2 = [(1, 1, 1)] * len(pts_2state)
        init3 = [(1, 1, 1)] * len(pts_3state)

        def enum_root(
            rem: int,
            max_csz: int,
            min_cid: int,
            h3_cnt: int,
            p2: list[tuple[int, int, int]],
            p3: list[tuple[int, int, int]],
        ) -> None:
            nonlocal total_d8
            if rem == 0:
                if h3_cnt < 2:
                    return
                total_d8 += 1
                s2 = tuple(
                    (ev[0] * pr[0] + ev[1] * pr[1] + ev[2] * pr[2]) % mod
                    for ev, pr in zip(pts_2state, p2)
                )
                s3 = tuple(
                    (ev[0] * pr[0] + ev[1] * pr[1] + ev[2] * pr[2]) % mod
                    for ev, pr in zip(pts_3state, p3)
                )
                b2[s2] += 1
                b3[s3] += 1
                return
            need_h3 = max(0, 2 - h3_cnt)
            if rem < 4 * need_h3:
                return
            for csz in range(min(rem, max_csz, max_child_sz), 0, -1):
                for cid in by_size[csz]:
                    if csz == max_csz and cid < min_cid:
                        continue
                    nh3 = h3_cnt + (1 if heights[cid] == 3 else 0)
                    if rem - csz < 4 * max(0, 2 - nh3):
                        continue
                    np2 = [
                        ((pr[0] * ev[3][cid]) % mod, (pr[1] * ev[4][cid]) % mod, (pr[2] * ev[5][cid]) % mod)
                        for pr, ev in zip(p2, pts_2state)
                    ]
                    np3 = [
                        ((pr[0] * ev[3][cid]) % mod, (pr[1] * ev[4][cid]) % mod, (pr[2] * ev[5][cid]) % mod)
                        for pr, ev in zip(p3, pts_3state)
                    ]
                    enum_root(rem - csz, csz, cid, nh3, np2, np3)

        enum_root(n - 1, n - 5, 0, 0, init2, init3)
        c2 = sum(1 for cnt in b2.values() if cnt > 1)
        c3 = sum(1 for cnt in b3.values() if cnt > 1)
        total_2state_colls += c2
        total_3state_colls += c3
        if n == 13:
            assert c2 == 1 and c3 == 0, f"n=13 expected 1 two-state bare-hub collision and 0 three-state, got {c2}, {c3}"

    assert total_d8 == 7569, f"Expected 7569 Diameter-8 trees for 9 <= n <= 16, got {total_d8}"
    assert total_2state_colls == 4, f"Expected 4 two-state collision groups for 9 <= n <= 16, got {total_2state_colls}"
    assert total_3state_colls == 0, f"Expected 0 three-state collisions for 9 <= n <= 16, got {total_3state_colls}"

    print(
        f"[OK] 9 <= n <= 16 全部 {total_d8} 棵直径 8 无标号树扫描通过："
        f"二态 (g=0) 产生 {total_2state_colls} 组裸枢纽碰撞（始于 n=13），三态 (g!=0) centerCore 碰撞数为 0。"
    )


# ---------------------------------------------------------------------------
# 5. 校验 audit_summary.json 与 Lean 源码声明完备性（零 sorry）
# ---------------------------------------------------------------------------


def verify_lean_and_audit_manifest() -> None:
    summary = json.loads((HERE / "audit_summary.json").read_text(encoding="utf-8"))
    lean_src = (HERE / summary["lean_file"]).read_text(encoding="utf-8")

    # 剥离注释后检查无 sorry 关键字
    no_block = re.sub(r"/-.*?-/", "", lean_src, flags=re.DOTALL)
    no_comments = re.sub(r"--[^\n]*", "", no_block)
    assert not re.search(r"\bsorry\b", no_comments), "Found `sorry` in Lean proof code!"

    for thm in summary["verified_theorems"]:
        assert re.search(rf"\b(theorem|lemma)\s+{re.escape(thm)}\b", no_comments), (
            f"Missing theorem declaration `{thm}` in {summary['lean_file']}"
        )

    assert summary["sorry_count"] == 0
    assert summary["pure_mathlib_only"] is True
    print(
        f"[OK] {summary['lean_file']} 声明清单核对通过（{len(summary['verified_theorems'])} 条核心定理，零 sorry）。"
    )


def main() -> None:
    verify_higher_order_spray_hierarchy()
    verify_hankel_rank_blindness_and_separation()
    verify_six_skeleton_phi0_and_t1()
    verify_diameter_eight_center_core()
    verify_lean_and_audit_manifest()


if __name__ == "__main__":
    main()
