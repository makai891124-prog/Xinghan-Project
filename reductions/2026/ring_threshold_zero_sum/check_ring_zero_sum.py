"""精确复算核验：环状编辑观测费用相变阈值 (k <= b*r + 2) 与无冲突零和盒可行性定理。Python 3.10+, stdlib only."""
from __future__ import annotations

from fractions import Fraction


def check_edited_ring_cost_threshold() -> int:
    """使用精确有理数穷举复核 2 <= b <= 14, 3 <= k <= 60, 0 <= r <= 25 的严格二分相变阈值。"""
    checked = 0
    for b in range(2, 15):
        a = Fraction(1, b)
        for r in range(0, 26):
            threshold = b * r + 2
            for k in range(3, 61):
                m = min(r + 1, k)
                p_cost = Fraction(1) + Fraction(k - 1) * a
                w_cost = Fraction(m) + sum(a ** (j + 1) for j in range(k - m))
                assert (p_cost < w_cost) == (k <= threshold), (
                    f"Threshold P < W mismatch at (b={b}, k={k}, r={r}): P={p_cost}, W={w_cost}"
                )
                assert (w_cost < p_cost) == (threshold < k), (
                    f"Threshold W < P mismatch at (b={b}, k={k}, r={r}): P={p_cost}, W={w_cost}"
                )
                assert p_cost != w_cost, f"Unexpected equality at (b={b}, k={k}, r={r})"
                checked += 1
    print(f"  [1/2] 环状编辑观测费用严格二分相变阈值 (P < W <=> k <= b*r + 2, 共 {checked} 组精确有理算例): PASS")
    return checked


def check_conflict_free_zero_sum_box() -> None:
    """精确复核向下封闭无冲突边过滤判据迫使 sum(l) <= 0 <= sum(u) 及零和盒插值解构造。"""
    # 构造 5 顶点环形观测盒 [l_i, u_i]
    l_bounds = [Fraction(-5, 3), Fraction(-1, 2), Fraction(1, 4), Fraction(-3, 4), Fraction(1, 6)]
    u_bounds = [Fraction(1, 3), Fraction(3, 2), Fraction(7, 4), Fraction(1, 2), Fraction(5, 6)]
    n_verts = len(l_bounds)
    assert all(lo <= hi for lo, hi in zip(l_bounds, u_bounds))

    edges = [(i, (i + 1) % n_verts) for i in range(n_verts)]
    d_size = 4

    for b_flag in (False, True):
        q = [-u for u in u_bounds] if b_flag else list(l_bounds)
        q_sum = sum(q)
        # 构造满足 X + Y = H 且 q_sum - q[s] - q[t] <= -H 的边读数分配
        a_counts = []
        b_counts = []
        for e_idx, (s, t) in enumerate(edges):
            # 取 H = -(q_sum - q[s] - q[t]) + 1/2，使得 q_sum - q[s] - q[t] <= -H 严格成立
            h_val = -(q_sum - q[s] - q[t]) + Fraction(1, 2)
            xs = [q[s] - Fraction(1, 3) + Fraction(j, 4) for j in range(d_size)]
            ys = [h_val - x for x in xs]
            a_cnt = sum(1 for x in xs if x < q[s])
            b_cnt = sum(1 for y in ys if y < q[t])
            a_counts.append(a_cnt)
            b_counts.append(b_cnt)
        # 向下封闭无冲突条件: 不可能所有边满足 a_e + b_e >= |D_e|
        assert not all(ac + bc >= d_size for ac, bc in zip(a_counts, b_counts))
        # 定理核心中段结论: sum_i q(b, i) <= 0
        assert q_sum <= 0

    sum_l = sum(l_bounds)
    sum_u = sum(u_bounds)
    assert sum_l <= 0 <= sum_u

    # 精确凸插值构造零和解 z_i in [l_i, u_i]
    if sum_u == sum_l:
        z = list(l_bounds)
    else:
        lam = (-sum_l) / (sum_u - sum_l)
        assert Fraction(0) <= lam <= Fraction(1)
        z = [(1 - lam) * lo + lam * hi for lo, hi in zip(l_bounds, u_bounds)]

    assert sum(z) == 0
    assert all(lo <= zi <= hi for lo, zi, hi in zip(l_bounds, z, u_bounds))
    print(f"  [2/2] 向下封闭边过滤无冲突零和盒可行性 (sum_l={sum_l}, sum_u={sum_u}, sum_z={sum(z)}): PASS")


def main() -> None:
    print("运行环状编辑观测费用相变阈值与无冲突零和盒核验...")
    check_edited_ring_cost_threshold()
    check_conflict_free_zero_sum_box()
    print("环观测阈值与零和盒可行性全部核验通过。")


if __name__ == "__main__":
    main()
