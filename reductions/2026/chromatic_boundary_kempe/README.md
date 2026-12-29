# 树的连通边界多项式、等分印记反演与双色交替环配对

公开研究附录 · 2026 年 12 月

本目录收录与星汉计划“[观测与四色](../../../four-color/README.md)”主线直接衔接的两组组合观测结构定理与精确复算程序：一组讨论**有限树在局部着色与割分解观测下的结构降阶与边界多项式判据**，另一组讨论**双色 Kempe 交替轨道无公共布尔不变量如何自动迫使全图边集唯一划分**。原创 Lean 4 源码与 Python 复算脚本按仓库根目录 [MIT License](../../../LICENSE) 提供，说明文档按 [CC BY 4.0](../../../LICENSE-DOCS.md) 提供。

## 与“观测与四色”主线的数学衔接

1. **边界权 `2/3` 的连通诱导子图读数（`connectedBoundaryPoly`）**：
   在[边界分簇](../../../four-color/outer-classes.md)与[边界的两种权](../../../four-color/boundary-weight.md)中，一个连通区域 $C \subseteq V$ 对外部的耦合强度完全由跨边界边数 $|\partial_G(C)|$ 决定。对有限树 $T$，取边界衰减底数 $Y = 2/3$ 构造有理单变元多项式
   $$A_G(X) = \sum_{C \subseteq V,\; G[C]\text{ 连通}} \left(\frac{2}{3}\right)^{|\partial_G(C)|} X^{|C|},$$
   可在不显式枚举高阶色名的前提下直接由生成子森林剖面（等价于普通色对称函数）及其偏导恢复；特别地，同色对称函数的两棵树同构，当且仅当各存在一片 1 度叶子 $v, w$ 使删叶子树 $T - v$ 与 $T' - w$ 具有相同的 $2/3$ 连通边界多项式。
2. **等 $b$ 细分印记反演与均匀有根积降阶（`uniformRootedProduct`）**：
   将骨架树每条边等分为长为 $b \ge 2$ 的路径，或以固定有根树 $(B, r_0)$ 在每个顶点做均匀有根积扩张，相当于把局部观测刻度统一放大而不改变高层骨架耦合。利用子森林分块印记反演与截断幂级数高次根唯一性，可在保持同色对称等价的同时将对比树严格降阶。树色对称函数的三条结构归约理论参见 Shuhao Yan（2026，[doi:10.5281/zenodo.25647288](https://doi.org/10.5281/zenodo.25647288)，MIT License）。
3. **双色 Kempe 交替连通与边集唯一划分（`kempe_alternating_unique_edge_partition`）**：
   在[只留在一个点](../../../four-color/solo-clock.md)与双色交替链分析中，若 $n - 1$（$n \ge 3$）份无不动点对合 $F_0, \dots, F_{n-2}$ 满足任意两份不同对合 $F_i, F_j$ 不允许非平凡公共布尔不变量（即两色交替行走连通全体顶点，对应 Kotzig 完美一因子分解的单哈密顿圈条件），则无需假定各对合边集不交，单靠双色观测不可分性即可推出每一对不同顶点 $\{x, y\}$ 恰由唯一一份对合配对。

## 文件与复核

- [ChromaticBoundaryKempe.lean](ChromaticBoundaryKempe.lean)：仅依赖 `Mathlib`（Lean 4.36.0，零 `sorry`，标准三公理 `[propext, Classical.choice, Quot.sound]`）的独立形式化定理文件，证明 `kempe_alternating_unique_edge_partition`、`frontier_compl`、`connectedBoundaryPoly` 与 `rootedProductLiftIso`。
- [check_chromatic_boundary.py](check_chromatic_boundary.py)：仅用 Python 3.10+ 标准库（`fractions.Fraction` 精确有理数算术）的复算脚本：
  1. 穷举 $2 \le n \le 8$ 全部 47 棵非同构无标号树（OEIS A000055：`1, 1, 2, 3, 6, 11, 23`），检验全树 $2/3$ 连通边界多项式及“生成子森林剖面 + 单叶删除连通边界多项式”二元组零跨树碰撞；
  2. 对 $b = 2, 3$ 检验等 $b$ 细分印记系数反演恒等式 $\operatorname{count}_G(\ell)\cdot \operatorname{mult}(j, \ell) = \operatorname{count}_T(\operatorname{stamp}_{b,j}(\ell))$；
  3. 对 $K_4, K_6, K_8, K_{12}, K_{14}$ 构造 Kotzig 素数循环完美一因子分解，复核双色 Kempe 交替哈密顿单圈连通性与全图边集唯一覆盖。

在仓库根目录运行：

```sh
python -X utf8 reductions/2026/chromatic_boundary_kempe/check_chromatic_boundary.py
```
