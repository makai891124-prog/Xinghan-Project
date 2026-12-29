# 局部 Frobenius 谱窗口上界与二次对偶 Hilbert 偶次支配

公开研究附录 · 2026 年 12 月

本目录收录与星汉计划“[算术与观测](../../../arithmetic/README.md)”主线直接衔接的两组代数与谱估计形式化定理及精确有理数复算程序：一组刻画**局部非阿基米德 Weil–Deligne 单值块在酉自对偶配对下的 $q^{1/2}$ 谱窗口边界与无分叉坍缩**，另一组刻画**二次碰撞商代数的交错 Hilbert 互逆消去与偶次奇偶折叠支配不等式**。原创 Lean 4 源码与 Python 复算脚本按仓库根目录 [MIT License](../../../LICENSE) 提供，说明文档按 [CC BY 4.0](../../../LICENSE-DOCS.md) 提供。

## 与“算术与观测”主线的数学衔接

1. **局部单值块对称消去与 $q^{1/2}$ 谱窗口（`unitary_self_dual_spectral_bound`）**：
   在局部算术表示与迹公式谱分解中，剩余域基数为 $q > 1$ 的局部 Weil–Deligne 单值幂零块两端中心化权指数 $(2j - (m-1))/2$ 与 $(2(m-1-j) - (m-1))/2$ 严格互反。当自对偶酉配对给出二阶模预算 $|\mu|^2 \le q$ 时，Frobenius 特征值一致受控于局部窗口 $|\mu| \le q^{1/2}$；而在无单值分叉的纯酉情形（$|\mu| = 1$）下严格退化至内部 $|\mu| < q^{1/2}$。
2. **奇偶 Euler 因子消去与二次对偶偶次折叠支配（`koszul_even_fold_coeff_ge`）**：
   在[算术张量与并行观测](../../../arithmetic/r26atg.md)及分次碰撞商代数 $Q = T(V)/\langle v^2 : v \in X\rangle$ 中，设字空间维数级数 $A(X) = \sum_{n \ge 0} a_n X^n$ 与交错锥级数 $J(X) = \sum_{j \ge 0} (-1)^j h_j X^j$ 满足互逆恒等式 $A(X)J(X) = 1$。由奇偶对称线性因子消去 $(1 - X^d)(1 + X^d) = 1 - X^{2d}$，正号 Euler 级数 $G_+(X)$ 与交错级数 $J(X)$ 的乘积折叠为纯偶次非负级数 $S(X) = 1 + \sum_{k \ge 1} h_k X^{2k}$，从而给出恒等式 $G_+(X) = S(X)A(X)$ 与逐阶系数无条件支配界 $a_n \le [X^n]G_+(X)$。

## 文件与复核

- [FrobeniusSpectralBound.lean](FrobeniusSpectralBound.lean)：仅依赖 `Mathlib`（Lean 4.36.0，零 `sorry`，标准三公理 `[propext, Classical.choice, Quot.sound]`）的独立形式化文件，证明 `isometry_eigenvalue_norm_one`、`monodromy_extremal_exponent_cancel`、`unitary_self_dual_spectral_bound`、`unramified_strict_spectral_gap`、`euler_parity_factor_sq`、`koszul_even_fold_eq_mul` 与 `koszul_even_fold_coeff_ge`。
- [check_frobenius_spectrum.py](check_frobenius_spectrum.py)：仅用 Python 3.10+ 标准库（`fractions.Fraction` 精确形式幂级数运算）的复算脚本，核验前 10 个素数局部 Weil–Deligne 酉自对偶单值块的 $q^{1/2}$ 谱窗口界，以及多射线锥族（$14$ 阶截断）与 $E_8$ 极小幂零锥前缀（$l_1 = 248, l_2 = 3876, a_2 = 34504$）的互逆消去与偶次支配恒等式。

在仓库根目录运行：

```sh
python -X utf8 reductions/2026/frobenius_spectral_window/check_frobenius_spectrum.py
```
