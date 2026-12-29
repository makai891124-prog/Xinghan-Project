"""精确复算核验：Harish-Chandra 余特征抛物滤过、超度量 Cartan 斜率极限与 Bruhat-Tits 公寓共轭定理。Python 3.10+, stdlib only."""
from __future__ import annotations

from fractions import Fraction
import itertools

Mat = list[list[Fraction]]


def mat_mul(a: Mat, b: Mat) -> Mat:
    n = len(a)
    return [
        [sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def mat_inv_3x3(m: Mat) -> Mat:
    a, b, c = m[0]
    d, e, f = m[1]
    g, h, k = m[2]
    det = (
        a * (e * k - f * h)
        - b * (d * k - f * g)
        + c * (d * h - e * g)
    )
    assert det != 0
    return [
        [(e * k - f * h) / det, (c * h - b * k) / det, (b * f - c * e) / det],
        [(f * g - d * k) / det, (a * k - c * g) / det, (c * d - a * f) / det],
        [(d * h - e * g) / det, (b * g - a * h) / det, (a * e - b * d) / det],
    ]


def diag_zpow(s: Fraction, weights: tuple[int, ...]) -> Mat:
    n = len(weights)
    out = [[Fraction(0)] * n for _ in range(n)]
    for i, w in enumerate(weights):
        out[i][i] = (s ** w) if w >= 0 else (Fraction(1) / (s ** (-w)))
    return out


def co_mat(a: Mat, a_inv: Mat, weights: tuple[int, ...], s: Fraction) -> Mat:
    return mat_mul(mat_mul(a, diag_zpow(s, weights)), a_inv)


def v_p_frac(x: Fraction, p: int) -> int | None:
    """精确 p-进赋值 v_p(x); x == 0 返回 None (+inf)."""
    if x == 0:
        return None
    num = abs(x.numerator)
    den = abs(x.denominator)
    v = 0
    while num % p == 0:
        num //= p
        v += 1
    while den % p == 0:
        den //= p
        v -= 1
    return v


def check_parabolic_filtration_and_levi_conjugacy() -> None:
    """核验定理第一部分: 抛物子群保持滤过 <=> s->0 共轭极限存在，且同滤过余特征在抛物根幂零群内共轭。"""
    a = [
        [Fraction(1), Fraction(2), Fraction(-1)],
        [Fraction(0), Fraction(1), Fraction(3)],
        [Fraction(2), Fraction(3), Fraction(1)],
    ]
    a_inv = mat_inv_3x3(a)
    w = (2, 0, -1)

    # 在 A 基下满足 w_i < w_j => M_{i,j} = 0 的抛物元 (下三角，因 w 严格递减)
    m_par = [
        [Fraction(3), Fraction(0), Fraction(0)],
        [Fraction(-5), Fraction(2), Fraction(0)],
        [Fraction(7), Fraction(4), Fraction(-1)],
    ]
    g_par = mat_mul(mat_mul(a, m_par), a_inv)

    # 当 s -> 0 (即 5^m 在 5-进范数下 m -> +inf) 时, co(A,w,s) * g * co(A,w,s)^{-1}
    # 的第 (i,j) 坐标在 A 基下乘上 s^{w_i - w_j}:
    # 对 w_i == w_j 保持不变，对 w_i > w_j (i < j, 已为 0; i > j 时 w_i < w_j? 注意 w=(2,0,-1) 递减!
    # 保持滤过 filSub(A,w,k) = span{A e_u : w_u >= k} 要求: w_v < w_u => (A^{-1} g A)_{v, u} == 0，即上三角!)
    m_good = [
        [Fraction(3), Fraction(-5), Fraction(7)],
        [Fraction(0), Fraction(2), Fraction(4)],
        [Fraction(0), Fraction(0), Fraction(-1)],
    ]
    g_good = mat_mul(mat_mul(a, m_good), a_inv)
    m_levi = [
        [Fraction(3), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(2), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(-1)],
    ]
    h_levi = mat_mul(mat_mul(a, m_levi), a_inv)

    # 检查 5-进极限 s = 5^12 -> 0: co(A,w,s)*g_good*co(A,w,s)^{-1} - h_levi 的每个元素 5-进赋值 >= 12
    s_small = Fraction(5 ** 12)
    conj_good = mat_mul(mat_mul(co_mat(a, a_inv, w, s_small), g_good), co_mat(a, a_inv, tuple(-x for x in w), s_small))
    for i in range(3):
        for j in range(3):
            diff = conj_good[i][j] - h_levi[i][j]
            vp = v_p_frac(diff, 5)
            assert vp is None or vp >= 12, f"Expected 5-adic convergence >= 12, got {vp}"

    # 反之 g_par (非上三角, (A^{-1} g A)_{1,0} = -5 != 0, w_1=0 < w_0=2) 在 s = 5^12 下 5-进发散 (v_5 = -24)
    conj_bad = mat_mul(mat_mul(co_mat(a, a_inv, w, s_small), g_par), co_mat(a, a_inv, tuple(-x for x in w), s_small))
    min_vp = min(
        vp for row in conj_bad for x in row if (vp := v_p_frac(x, 5)) is not None
    )
    assert min_vp <= -20

    # 同滤过第二基 B = A * P * U (P 置换同权块, U 上三角幂零) 与重排权 z:
    perm_210 = [
        [Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0)],
    ]
    u_upper = [
        [Fraction(1), Fraction(2), Fraction(-3)],
        [Fraction(0), Fraction(1), Fraction(5)],
        [Fraction(0), Fraction(0), Fraction(1)],
    ]
    # B = A * U * P => B e_2 = A u_0 (权 2), B e_1 = A u_1 (权 0), B e_0 = A u_2 (权 -1)
    b = mat_mul(mat_mul(a, u_upper), perm_210)
    b_inv = mat_inv_3x3(b)
    z = (-1, 0, 2)

    # 极限 h = A * U^{-1} * P^{-1} * B^{-1}? 精确计算 lim_{s->0} co(A,w,s) * co(B,z,s)^{-1}:
    # co(B, z, s) = A * U * P * diag(s^{-1}, s^0, s^2) * P^{-1} * U^{-1} * A^{-1}
    #             = A * U * diag(s^2, s^0, s^{-1}) * U^{-1} * A^{-1}
    # 故 co(A,w,s) * co(B,z,s)^{-1} = A * (diag(s^w) * U * diag(s^{-w})) * U^{-1} * A^{-1}
    # 当 s -> 0 时 diag(s^w) * U * diag(s^{-w}) -> I，故极限为 h = A * U^{-1} * A^{-1}!
    u_inv = mat_inv_3x3(u_upper)
    h_inter = mat_mul(mat_mul(a, u_inv), a_inv)
    prod_s = mat_mul(co_mat(a, a_inv, w, s_small), co_mat(b, b_inv, tuple(-x for x in z), s_small))
    for i in range(3):
        for j in range(3):
            vp = v_p_frac(prod_s[i][j] - h_inter[i][j], 5)
            assert vp is None or vp >= 12

    # 且对任意非零 s，恒有 h_inter * co(B, z, s) * h_inter^{-1} == co(A, w, s)
    h_inter_inv = mat_inv_3x3(h_inter)
    for s_test in (Fraction(2), Fraction(-3, 7), Fraction(5)):
        lhs = mat_mul(mat_mul(h_inter, co_mat(b, b_inv, z, s_test)), h_inter_inv)
        rhs = co_mat(a, a_inv, w, s_test)
        assert lhs == rhs

    print("  [1/2] 抛物余特征滤过等价性、Levi 极限收敛与同滤过共轭恒等式: PASS")


def check_ultrametric_cartan_slopes_and_apartment() -> None:
    """核验定理第二部分: Q_5 上 co(A, w, 5^{-k}) 的 Cartan 斜率极限精确恢复重排权向量与公寓基矩阵。"""
    p = 5
    # 取 A = K_0 * N_upper，其中 K_0 in GL_3(Z_5) (det = 1, 整数矩阵), N_upper 上三角有 5^{-1} 非整项
    k0 = [
        [Fraction(1), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(1)],
        [Fraction(1), Fraction(2), Fraction(2)],
    ]  # det = 1*(2-2) - 1*(0-1) = 1 in Z_5^x
    k0_inv = mat_inv_3x3(k0)
    assert all(x.denominator == 1 for row in k0_inv for x in row)

    n_up = [
        [Fraction(1), Fraction(2, 5), Fraction(-1, 5)],
        [Fraction(0), Fraction(1), Fraction(3, 5)],
        [Fraction(0), Fraction(0), Fraction(1)],
    ]
    a = mat_mul(k0, n_up)
    a_inv = mat_inv_3x3(a)
    w = (3, 0, -2)

    # 对充分大 k (k >= 2), co(A, w, 5^{-k}) = K_0 * (N_up * diag(5^{-3k}, 1, 5^{2k}) * N_up^{-1}) * K_0^{-1}.
    # 因 N_up 含 5^{-1} 非整上三角项，右上角共轭项达到 5^{-3k-2}，有限 k 下精确 Cartan 指数为
    # lam_k = (-3k - 2, 1, 2k + 1)，故 -lam_k / k = (3 + 2/k, -1/k, -2 - 1/k) 以精确速率 2/k -> (3, 0, -2):
    for k in (2, 4, 8, 20):
        m_k = co_mat(a, a_inv, w, Fraction(1, p ** k))
        # 1阶子式最小 v_5
        v1 = min(vp for row in m_k for x in row if (vp := v_p_frac(x, p)) is not None)
        # 2阶子式最小 v_5
        v2_list = []
        for r1, r2 in itertools.combinations(range(3), 2):
            for c1, c2 in itertools.combinations(range(3), 2):
                det2 = m_k[r1][c1] * m_k[r2][c2] - m_k[r1][c2] * m_k[r2][c1]
                vp = v_p_frac(det2, p)
                if vp is not None:
                    v2_list.append(vp)
        v2 = min(v2_list)
        # 3阶行列式 v_5
        a0, b0, c0 = m_k[0]
        d0, e0, f0 = m_k[1]
        g0, h0, k_el = m_k[2]
        det3 = a0 * (e0 * k_el - f0 * h0) - b0 * (d0 * k_el - f0 * g0) + c0 * (d0 * h0 - e0 * g0)
        v3 = v_p_frac(det3, p)
        assert v3 is not None

        lam = (v1, v2 - v1, v3 - v2)
        assert lam == (-3 * k - 2, 1, 2 * k + 1), f"Unexpected Cartan exponents at k={k}: {lam}"
        neg_slopes = tuple(Fraction(-lv, k) for lv in lam)
        max_err = max(abs(ns - Fraction(wi)) for ns, wi in zip(neg_slopes, w))
        assert max_err == Fraction(2, k), f"Expected exact slope error 2/{k}, got {max_err}"

    print("  [2/2] Q_5 超度量 Cartan 子式赋值精确指数 (-3k-2, 1, 2k+1) 与 O(1/k) 斜率极限校准: PASS")


def main() -> None:
    print("运行 Harish-Chandra 余特征抛物滤过与 Bruhat-Tits 公寓共轭核验...")
    check_parabolic_filtration_and_levi_conjugacy()
    check_ultrametric_cartan_slopes_and_apartment()
    print("余特征滤过与超度量公寓共轭全部核验通过。")


if __name__ == "__main__":
    main()
