# 树色高阶 `Spray` 变分相消、$4\times 4$ Hankel 行列式秩盲区与后续攻关计划

公开研究附录 · 2026 年 12 月

本目录收录围绕有限树色对称函数（Chromatic Symmetric Function, CSF）高阶展开、对称相消与观测秩盲区完成的**独立纯 `Mathlib`（Lean 4.36.0）形式化定理**、**标准库精确复算程序**以及面向剩余三个开放猜想的 **[《色树重构与高阶对称相消后续攻关计划书》](CONTINUATION_PLAN.md)**。原创 Lean 4 源码与 Python 复算脚本按仓库根目录 [MIT License](../../../LICENSE) 提供，说明文档与攻关计划书按 [CC BY 4.0](../../../LICENSE-DOCS.md) 提供。

## 与星汉计划两条主线的数学衔接

1. **接续“[观测与四色](../../../four-color/README.md)”——局部距离何时在原点消去、又在第几阶变分中显影**：
   在[两端一起看](../../../four-color/marked/reach.md)与[多放一个点](../../../four-color/marked/tangent.md)中，两份内部接法不同的网络可以在原点与一次变分下给出完全相同的读数，直到补足更高阶的多点耦合才暴露差额。对任意交换环 $R$ 与中心化矩序列 $\mu : \mathbb{N} \to R$（$\mu_0 = 1, \mu_1 = 0$），在树顶点置入变分标记 $V(t) = 1 + tX$ 并沿每条边施加保留减切断中心化算子 $\operatorname{center}_\mu(p) = p - \mu(p)$，得到任意阶生成子森林矩探针 $\operatorname{mom}_\mu(\operatorname{probe}_\mu(t, T))$：
   - **零阶 `[t⁰]` 全程距离相消（`probe_zero_eq_plainShape`）**：在 $t = 0$ 处，所有悬臂长度与所有二度细分链内部间隔恒等抵消，读数精确退化为纯枢纽基数 Steiner 多项式 $\Phi_0$；
   - **一阶 `[t¹]` 背景对消（`Matched.zero`）**：在 `Overlay` 质量配对条件下，零阶大背景项自动对消，线性通量残差一举分离 $n = 19$ 子立方同骨架双通道屏障（`syzygyTotalPath6_19`）、$n = 24$ 跨骨架屏障（`syzygyCrossSkeleton24`）以及 $n = 24$ 三通道（`Spin × Percolation × Grid`）同时全湮灭对（`syzygyUltimatePath6_24`）；
   - **四阶 `[t⁴]` 行列式浮现（`syzygyHankelPath6_24_t0_t3_cancel_and_t4_hankel_det`）**：在 $n = 24$ 最强同枢纽非反演间隙对 $(2,0,1,2,1)$ 与 $(2,1,2,0,1)$ 上，**零阶、一阶、二阶、三阶变分对一切矩序列 $\mu$ 恒为零**，而在四阶 `[t⁴]` 处所有低阶交叉项完全相消，精确收敛为 $-3\det[\mu_{i+j}]_{0 \le i, j \le 3}$。

2. **接续“[算术与观测](../../../arithmetic/README.md)”——观测调色板基数与 Hankel 矩矩阵秩盲区**：
   为什么一切二态（黑白）与三态传递矩阵读数都会在特定高阶树对前“集体失明”？本模块形式化证明了 $4 \times 4$ Hankel 矩矩阵的加权 Vandermonde 平方分解（`hankelMatrix4_four_point_vandermonde`）：
   $$\det\bigl[\mu_{i+j}\bigr]_{0 \le i,j \le 3} = w_1 w_2 w_3 w_4 \prod_{1 \le a < b \le 4} (x_b - x_a)^2.$$
   由此直接推出**秩 $\le 3$ 调色板盲区定理（`hankelMatrix4_three_point_zero`）**：任何至多支撑在 $3$ 个状态权值上的观测测度（$\mu_k = \sum_{a=1}^3 w_a x_a^k$）恒使 $\det H_4(\mu) = 0$，从而在前四阶变分内无法分辨 `syzygyHankelPath6_24`；反之，只要取任意严格递增的正权 $4$ 点有理调色板（如 $x = (-3, -1, 1, 3)$，$w_a = 1/4$），行列式即严格为正（$\det H_4 = 2304$，$\Delta_4 = -6912 \neq 0$）。这从代数根源上解释了有限状态局部传递矩阵的能力边界。

## 核心文件与内容概览

- **[ChromaticTreesHigherOrderHankel.lean](ChromaticTreesHigherOrderHankel.lean)**（3,578 行，纯 `Mathlib`，Lean 4.36.0，零 `sorry`，仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`）：
  1. `two_pow_add_inj`、`tree_diam_le_internalCount_add_one`、`rootedProduct_internalCount_le_branchCount`：无预设和条件的二次幂二分单射、树直径内点界与均匀有根积内点升分支点单调性；
  2. `probe_zero_eq_plainShape`、`push_probe`、`listMom_listProbe_eq_mom_probe`：任意交换环上 `Spray` 中心化子森林矩算子的基变换函子性、零阶悬臂/间隔全相消定理与可计算系数表同构桥；
  3. `Matched.zero`：一阶变分 `Cell / Overlay / Form` 背景自动对消演算；
  4. `Jet1 R`、`Jet4 R`、`hankelMatrix4_det_eq_hankel4`、`hankelMatrix4_four_point_vandermonde`、`hankelMatrix4_three_point_zero`、`hankelMatrix4_four_point_pos`：截断 1-Jet 与 4-Jet 交换环实例、$4 \times 4$ Hankel 行列式闭式与 Vandermonde 平方分解、三态盲区与四态严格正定性；
  5. `syzygyTotalPath6_19_t0_cancel_and_t1_sep`、`syzygyCrossSkeleton24_t0_cancel_and_t1_sep`、`syzygyUltimatePath6_24_t0_cancel_and_t1_sep`、`syzygyHankelPath6_24_t0_t3_cancel_and_t4_hankel_det`、`syzygyHankelPath6_24_three_point_blind_and_four_point_separated`：$n = 19$ 与 $n = 24$ 四级高阶对称相消与分离定理。
- **[check_chromatic_trees_hankel.py](check_chromatic_trees_hankel.py)**（仅用 Python 3.10+ 标准库）：
  1. 在 $\mathbb{Z}[\mu_2, \mu_3, \dots]$ 上精确复算 `Spray.probe` 的 `[t⁰..t⁴]` 多元多项式展开，核验 $n=21$、`n=19` 及 $n=24$ 全部 5 组 `(Grid × Spin)` 碰撞对的相消阶数与闭式残差；
  2. 用 `fractions.Fraction` 精确验证 $4\times 4$ Hankel 行列式 Vandermonde 平方恒等式、中心化 3 点调色板恒零盲区与均衡 4 点调色板 $\Delta_4 = -6912$；
  3. 穷举 $4 \le L \le 15$ 全部 3,634 组规范六枢纽权重，核验 `fiveStar / fourFork / doubleFork / symFork` 同骨架 $\Phi_0$ 零碰撞及 `longFork / path6` 残余参数对的 `[t¹..t²]` 全分离；
  4. 穷举 $9 \le n \le 16$ 全部 7,569 棵无标号直径 8 树，核验二态（$g=0$）自 $n=13$ 起出现 4 组裸枢纽碰撞而三态（$g \neq 0$）`centerCore` 零碰撞；
  5. 自动校验 [audit_summary.json](audit_summary.json) 与 Lean 源码定理声明（零 `sorry`）。
- **[CONTINUATION_PLAN.md](CONTINUATION_PLAN.md)**：**《色树重构与高阶对称相消后续攻关计划书》**——系统梳理 $n \le 18$ 全树形式化闭环与 `63.26M` 自由树复算基线，给出直径 8 重构、六分支重构与一般 Stanley 树同构猜想（`ProperCore 6 10 32`）的分阶段形式化路线图、精确子引理接口与验证门禁。

## 配套超大规模形式化归档与边界说明

- 依赖社区已验收 `Conjectures.ChromaticTrees.*` 基础模块的 **38 个锁定环境前沿形式化模块**（共 `190,246` 行 Lean 4.36.0 代码，`2,492` 条定理与引理，零 `sorry`，闭合 $n \le 18$ 全部 `225,212` 棵有限树并给出 `19 ≤ n` 非循环双向最小缺口等价 `T ↔ C`）及 37 个零导入字面零公理 `[]` 认知核心模块（`M01`–`M41`）已同步归档于本人开源仓库 [`makai891124-prog/das-mathpy-universal-toolkit`](https://github.com/makai891124-prog/das-mathpy-universal-toolkit)（见 `frontier_formalizations/chromatic_trees_24h/` 与 `docs/CHROMATIC_TREES_24H_FRONTIER_MONOGRAPH.md`）。
- 严格遵循证据边界：本目录仅发布已完整机器核验（零 `sorry`、标准三公理）的独立纯 `Mathlib` 定理、可复现计算程序与后续攻关计划书；**不包含**任何未获平台正式验收的 `Conjectures.*` 题面提交源码，也**不包含**任何私密回执或令牌。

## 快速复核

在仓库根目录运行（仅需 Python 3.10+ 标准库）：

```sh
python -X utf8 reductions/2026/chromatic_trees_higher_order_hankel/check_chromatic_trees_hankel.py
```

在具备 `Mathlib`（Lean `v4.36.0`）缓存的工程环境中复编独立 Lean 模块：

```sh
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false reductions/2026/chromatic_trees_higher_order_hankel/ChromaticTreesHigherOrderHankel.lean
```
