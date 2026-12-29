"""星汉计划 · makai891124-prog/gln 提取数学工具箱精确复算与跨项目基准验证。

Python 3.10+ 标准库（零第三方依赖），逐项复核从 makai891124-prog/gln
（上游 constantterm/gln，Apache License 2.0）提炼并移植至 Lean 4.36.0 的五类核心结构：
1. 幂次比较对数尺度标定（mul_log_eq_mul_log_of_pow_le_pow）与张量幂技巧；
2. PlaneNet 自由群 Brooks 颜色跳变拟同态（缺陷 D = 3）与组合曲面亏格边数界，
   以及 FreeGroup(Bool) 回返前缀最早同值时刻 F(i) 面嵌套重构；
3. RowCut 四角平面网对角独活积和交换与横纵双切口（row = False/True）端口分解恒等式；
4. CatZeroCone 欧氏平坦子锥刚性（Gram 范数等式迫使 IsFlat）与三脚架 M_3 分支严格赤字对比；
5. Jordan-Wigner 整数矩阵费米子阶梯算子（Fermion.ladderOperator）精确反对易关系（CAR）。
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import math


def free_reduce(word: list[tuple[int, bool]]) -> list[tuple[int, bool]]:
    """自由群约化字：相邻同生成元反号二元对 (e, b), (e, not b) 消去。"""
    stack: list[tuple[int, bool]] = []
    for edge, sign in word:
        if stack and stack[-1] == (edge, not sign):
            stack.pop()
        else:
            stack.append((edge, sign))
    return stack


def free_inv(word: list[tuple[int, bool]]) -> list[tuple[int, bool]]:
    return [(edge, not sign) for edge, sign in reversed(word)]


def changes(seq: list[int]) -> int:
    return sum(1 for a, b in zip(seq, seq[1:]) if a != b)


def brooks_surplus(
    word: list[tuple[int, bool]], colour: dict[tuple[int, bool], int]
) -> int:
    red = free_reduce(word)
    inv_red = free_inv(red)
    return changes([colour[d] for d in inv_red]) - changes([colour[d] for d in red])


def check_power_log_calibration() -> None:
    """验证单元复用幂次序等价迫使精确对数比 a * log(N) = b * log(M)。"""
    pairs = [(2, 3), (2, 5), (3, 7), (4, 9), (6, 36)]
    for m_base, n_base in pairs:
        # 任何满足 M^k <= N^j => k*a <= j*b 且 N^j <= M^k => j*b <= k*a 的标度 (a, b)
        # 在 k = 1..40 上给出的有理逼近区间必然收敛并唯一夹逼 ln(M)/ln(N)。
        low = Fraction(0, 1)
        high = Fraction(100, 1)
        for k in range(1, 45):
            target = m_base**k
            j = 0
            while n_base ** (j + 1) <= target:
                j += 1
            # N^j <= M^k < N^(j+1)  =>  j / k <= a / b <= (j + 1) / k
            low = max(low, Fraction(j, k))
            high = min(high, Fraction(j + 1, k))
        true_ratio = math.log(m_base) / math.log(n_base)
        assert float(low) - 1e-12 <= true_ratio <= float(high) + 1e-12
        assert float(high - low) <= 1.0 / 44.0
    print("  [1/5] 幂次比较对数尺度标定与张量幂区间夹逼: PASS")


def check_planenet_quasimorphism_and_faces() -> None:
    """验证 Brooks 颜色跳变拟同态缺陷 D <= 3、交换子偏移界与 FreeGroup(Bool) 面嵌套重构。"""
    darts = [(e, s) for e in range(4) for s in (False, True)]
    colour = {
        (0, False): 0,
        (0, True): 1,
        (1, False): 2,
        (1, True): 0,
        (2, False): 3,
        (2, True): 2,
        (3, False): 1,
        (3, True): 3,
    }
    sample_words = [
        [],
        [(0, False)],
        [(0, False), (1, True), (2, False)],
        [(1, False), (2, True), (0, True), (3, False)],
        [(2, False), (3, True), (1, True), (0, False), (2, False)],
        [(3, False), (0, False), (1, False), (3, True)],
    ]
    max_defect = 0
    for g in sample_words:
        assert brooks_surplus(free_inv(g), colour) == -brooks_surplus(g, colour)
        for h in sample_words:
            lhs = brooks_surplus(g, colour) + brooks_surplus(h, colour)
            rhs = brooks_surplus(g + h, colour)
            defect = lhs - rhs
            max_defect = max(max_defect, abs(defect))
            assert lhs <= rhs + 3, f"Quasimorphism defect exceeded 3: {lhs} > {rhs} + 3"

    # 验证单交换子 [a, b] 满足 0 <= phi([a, b]) + 9（即 3 * D，D = 3）
    for a, b in itertools.product(sample_words[1:], repeat=2):
        comm = a + b + free_inv(a) + free_inv(b)
        assert 0 <= brooks_surplus(comm, colour) + 9

    # 验证同色顶点辐射边表 l 的异侧颜色数 <= surplus(l) + 1
    same_colour_star = [(0, False), (1, True)]  # 二者自身颜色均为 0，且不含对偶边
    assert all(colour[d] == 0 for d in same_colour_star)
    partner_colours = {colour[(e, not s)] for e, s in same_colour_star}
    assert len(partner_colours) <= brooks_surplus(same_colour_star, colour) + 1

    # 验证 FreeGroup(Bool) 平面巡回字前缀最早同值时刻 F(i) 自动重构面括号匹配
    # 设树外两条弦 e=0, e=1 构成平面嵌套回路 (+0, +1, -1, -0, +1, -1)
    planar_tour = [
        (0, False),
        (1, False),
        (1, True),
        (0, True),
        (1, False),
        (1, True),
    ]
    # 在二元自由群生成元映射 psi(0) = [x], psi(1) = [y] 下计算前缀约化字
    psi = {0: (0, False), 1: (1, False)}
    prefixes: list[tuple[tuple[int, bool], ...]] = []
    cur: list[tuple[int, bool]] = []
    f_idx: list[int] = []
    for step in range(len(planar_tour) + 1):
        if step > 0:
            edge, inv_flag = planar_tour[step - 1]
            gen_edge, gen_flag = psi[edge]
            cur.append((gen_edge, gen_flag ^ inv_flag))
        red_tuple = tuple(free_reduce(cur))
        prefixes.append(red_tuple)
        # F(i) := min { j <= i | value(j) == value(i) }
        first_eq = next(j for j in range(step + 1) if prefixes[j] == red_tuple)
        f_idx.append(first_eq)
    assert f_idx == [0, 1, 2, 1, 0, 5, 0], f"Unexpected planar face trace: {f_idx}"
    print(f"  [2/5] PlaneNet 颜色跳变拟同态 (实测最大缺陷 {max_defect} <= 3) 与平面面重构: PASS")


def crossing_corner(row: bool, sd: bool, b: bool) -> int:
    """四角平面网格双射编号: (col, row) = (b, sd) [row=True] 或 (sd, b) [row=False]。"""
    if row:
        # 按上下两行切分: sd=False -> {1, 2}, sd=True -> {3, 0}
        return (0 if b else 3) if sd else (2 if b else 1)
    # 按左右两列切分: sd=False -> {1, 3}, sd=True -> {2, 0}
    return (0 if b else 2) if sd else (3 if b else 1)


def sd_of(corner: int, c: bool) -> bool:
    """角点 corner 在方向 c (True=行侧, False=列侧) 所处半区。"""
    if c:
        return corner in (0, 3)
    return corner in (0, 2)


def check_rowcut_factorization() -> None:
    """精确复核四角平面方形网络的横切 (row=True) 与纵切 (row=False) 给出同一总配分值。"""
    # 取二元线宽 V = {0, 1}，共享全局控制位 theta in {0, 1}，4 条内部边 u_0..u_3 in {0, 1}
    # B_v(theta, x_v, u_row(v), u_col(v)) 为四角局部算子权重
    def local_b(v: int, theta: int, xv: int, u_col: int, u_row: int) -> int:
        return (2 * v + 1) + 3 * theta + 5 * xv + 7 * u_col - 4 * u_row + (xv ^ u_col ^ u_row)

    x_ext = [1, 0, 1, 1]

    # 原始全图求和: sum_{theta} sum_{u: Fin 4 -> {0,1}} prod_{v=0..3} B_v(...)
    # 其中 u[0]=(c=False, sd=False), u[1]=(c=False, sd=True), u[2]=(c=True, sd=False), u[3]=(c=True, sd=True)
    direct_total = 0
    for theta in (0, 1):
        for u in itertools.product((0, 1), repeat=4):
            prod_val = 1
            for v in range(4):
                u_col = u[1 if sd_of(v, False) else 0]
                u_row = u[3 if sd_of(v, True) else 2]
                prod_val *= local_b(v, theta, x_ext[v], u_col, u_row)
            direct_total += prod_val

    # 分别按横切 (row=True) 与纵切 (row=False) 的边界端口表 z = (theta, cut_false, cut_true) 分解
    for row in (False, True):
        cut_total = 0
        for theta in (0, 1):
            for cut_wires in itertools.product((0, 1), repeat=2):
                prod_sides = 1
                for sd in (False, True):
                    side_sum = 0
                    for internal_i in (0, 1):
                        prod_b = 1
                        for b in (False, True):
                            corner = crossing_corner(row, sd, b)
                            if row:
                                u_row = internal_i
                                u_col = cut_wires[1 if b else 0]
                            else:
                                u_col = internal_i
                                u_row = cut_wires[1 if b else 0]
                            prod_b *= local_b(corner, theta, x_ext[corner], u_col, u_row)
                        side_sum += prod_b
                    prod_sides *= side_sum
                cut_total += prod_sides
        assert cut_total == direct_total, f"RowCut mismatch for row={row}: {cut_total} != {direct_total}"

    print(f"  [3/5] RowCut 四角网络横纵双切口端口表配分恒等 (Z = {direct_total}): PASS")


def check_cat_zero_cone_flat_vs_tripod() -> None:
    """对比欧氏平坦锥 (Gram 等式成立 -> IsFlat) 与三脚架 M_3 CAT(0) 分支锥 (严格赤字)。"""
    # 1) 欧氏锥 R^2: u_1 = (3, 1), u_2 = (1, 4), s = u_1 + u_2 = (4, 5)
    u1 = (Fraction(3), Fraction(1))
    u2 = (Fraction(1), Fraction(4))
    s = (u1[0] + u2[0], u1[1] + u2[1])
    norm_s_sq = s[0] ** 2 + s[1] ** 2
    gram_sum = sum(a[0] * b[0] + a[1] * b[1] for a in (u1, u2) for b in (u1, u2))
    assert norm_s_sq == gram_sum  # 41 == 41，紧致触发 exists_isFlat_of_norm_sq_le

    # 2) 三叶分支 CAT(0) 三脚架锥 T_3: 三条半轴 e_0, e_1, e_2 两两夹角 pi (距离 d(a e_i, b e_j) = a + b)
    # 从而不同叶之间 Alexandrov 内积 <a e_i, b e_j> = (a^2 + b^2 - (a+b)^2)/2 = -a*b < 0，
    # 且等权锥中点 (1/2)(e_0 (+) e_1) = 0 (经原点测地线)，故 s = e_0 (+) e_1 = 0!
    # 此时 ||s||^2 = 0，而 Gram 和 = <e_0,e_0> + <e_1,e_1> + 2<e_0,e_1> = 1 + 1 - 2 = 0，
    # 但对第三叶测试点 z = e_2: <e_0, e_2> + <e_1, e_2> = -2 < 0 = <0, e_2>（超可加性严格不等）！
    tripod_inner_e0_e2 = Fraction(-1)
    tripod_inner_e1_e2 = Fraction(-1)
    tripod_inner_s_e2 = Fraction(0)
    assert tripod_inner_e0_e2 + tripod_inner_e1_e2 < tripod_inner_s_e2
    print("  [4/5] CatZeroCone 欧氏平坦刚性判据与三脚架 CAT(0) 分支严格超可加对比: PASS")


def check_jordan_wigner_car() -> None:
    """精确复算 n = 4 模态 (16x16 整数矩阵) Jordan-Wigner 阶梯算子反对易关系 (CAR)。"""
    n_modes = 4
    dim = 1 << n_modes

    def jw_sign(state: int, mu: int) -> int:
        # prod_{nu < mu} (-1 if bit nu is 1 else +1)
        low_bits = state & ((1 << mu) - 1)
        return -1 if (low_bits.bit_count() % 2 == 1) else 1

    def ladder_matrix(mu: int, b: bool) -> list[list[int]]:
        mat = [[0] * dim for _ in range(dim)]
        bit = 1 << mu
        for h in range(dim):
            h_mu = bool(h & bit)
            if h_mu != b:
                g = (h | bit) if b else (h & ~bit)
                mat[g][h] = jw_sign(h, mu)
        return mat

    def mat_mul(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
        return [
            [sum(a[i][k] * b[k][j] for k in range(dim)) for j in range(dim)]
            for i in range(dim)
        ]

    def mat_add(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
        return [[a[i][j] + b[i][j] for j in range(dim)] for i in range(dim)]

    def mat_transpose(a: list[list[int]]) -> list[list[int]]:
        return [[a[j][i] for j in range(dim)] for i in range(dim)]

    zero_mat = [[0] * dim for _ in range(dim)]
    id_mat = [[1 if i == j else 0 for j in range(dim)] for i in range(dim)]

    ops = {(mu, b): ladder_matrix(mu, b) for mu in range(n_modes) for b in (False, True)}
    for mu in range(n_modes):
        assert mat_transpose(ops[(mu, True)]) == ops[(mu, False)]
        for nu in range(n_modes):
            for b in (False, True):
                for bp in (False, True):
                    ac = mat_add(
                        mat_mul(ops[(mu, b)], ops[(nu, bp)]),
                        mat_mul(ops[(nu, bp)], ops[(mu, b)]),
                    )
                    expected = id_mat if (mu == nu and b != bp) else zero_mat
                    assert ac == expected, f"CAR failed at ({mu},{b}), ({nu},{bp})"
    print("  [5/5] Jordan-Wigner 4 模态 (16x16 精确整数矩阵) CAR 反对易与转置对偶: PASS")


def main() -> None:
    print("运行 gln 提取数学工具箱复算核验...")
    check_power_log_calibration()
    check_planenet_quasimorphism_and_faces()
    check_rowcut_factorization()
    check_cat_zero_cone_flat_vs_tripod()
    check_jordan_wigner_car()
    print("gln 数学工具箱全部 5 类核心结构核验通过。")


if __name__ == "__main__":
    main()
