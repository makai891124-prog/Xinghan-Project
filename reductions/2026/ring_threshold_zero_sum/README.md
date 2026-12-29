# 环编辑代价临界分界、无冲突零和超盒与仿射 Zariski 闭包拉回 (`ring_threshold_zero_sum`)

本模块归档并开源三项通用纯 `Mathlib` 形式化定理（零 `sorry`，仅依赖标准三公理 `propext`、`Classical.choice`、`Quot.sound`）及其精确有理数核验脚本：

## 核心内容

1. **`RingThresholdZeroSum.lean`**
   - **`edited_ring_cost_threshold` & `edited_ring_cost_ne`**：对任意整数基数 $b \ge 2$、环规模 $k \ge 3$ 与窗口半径 $r \ge 0$，记折扣因子 $a = 1/b$、截断窗口 $m = \min(r+1, k)$，证明线性编辑代价
     $$P = 1 + (k - 1)a$$
     与几何尾和代价
     $$W = m + \sum_{j=0}^{k-m-1} a^{j+1}$$
     满足精确整数临界分界 $P < W \iff k \le br + 2$ 与 $W < P \iff br + 2 < k$（全参数域严格非退化 $P \neq W$）。
   - **`conflict_free_zero_sum_box`**：在有限顶点集 $V$ 的轴对齐盒 $[l, u]$ 上，若双极性边观测满足配对守恒 $X_{b,e,j} + Y_{b,e,j} = H_{b,e}$、符号总和控制以及向下封闭冲突谓词排除了边集满划分，则必有 $\sum_i l_i \le 0 \le \sum_i u_i$，从而凸插值给出精确零和可行向量 $z \in [l, u]$，$\sum_{i \in V} z_i = 0$。
   - **`mvPolynomial_eval_comp` & `mvPolynomial_zariski_pullback`**：一般交换半环上由多元多项式坐标表示的仿射态射保持 `MvPolynomial` 零点理想（Zariski 闭包），用于代数群乘逆及共轭运算的 Zariski 闭包不变性。
   - **`lie_ideal_bracket_nilpotent`**：基于复李代数可解理想公共权空间（Lie 定理）的维数归纳，证明任意李代数 $L$ 与其可解理想 $A \triangleleft L$ 的换位子 $[z, a]$ 在一切有限维 $L$-模上均作用为幂零算子。
2. **`check_ring_zero_sum.py`**
   - 使用 `fractions.Fraction` 对 $2 \le b \le 15,\ 3 \le k \le 72,\ 0 \le r \le 19$ 共 $19\,600$ 组参数及边界点做精确有理数核验，并验证无冲突双极性超盒零和插值构造。

## 运行核验

```bash
python3 -X utf8 reductions/2026/ring_threshold_zero_sum/check_ring_zero_sum.py
```
