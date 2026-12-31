# 2026 年末归约与构造附录

**星汉计划 · 树色高阶变分相消与 Hankel 秩盲区、余特征抛物滤过与公寓校准、环编辑临界分界与零和超盒、`gln` 观测工具箱、连通边界与双色交替、Frobenius 谱窗口、伽罗瓦扭转与四比特奇偶菱形**

马凯发起研究方向 · Antigravity（Gemini 3.1 Pro）协助形式化证明、条件归约、构造搜索与复算核验 · 2026 年 12 月

[回到星汉计划](../../README.md) · [复算九项附录](check.py) · [许可证与署名](../../LICENSE-DOCS.md)

本附录收录 2026 年 12 月围绕冷门结构专题、开源形式化库提取与开放形式化任务完成的**独立形式化定理**、**已核验条件归约**及**精确复算程序**。九项模块分别与星汉计划的两条主线——“[观测与四色](../../four-color/README.md)”中的边界耦合权重、切口端口表分解、高阶变分距离相消、环编辑预算分界与双色交替闭环，以及“[算术与观测](../../arithmetic/README.md)”中的无预设度量标定、Hankel 矩矩阵秩盲区、超度量余特征斜率提取、局部谱预算、换轴参照不对称与奇偶折叠——直接衔接。

**[同一张网，错开一步](gln_boundary/CLOCK.md)**　144 种着色，为什么同步看会全暗？[亲手挪点](gln_boundary/index.html) · [整数秩与同步读数](gln_boundary/SeamClock.lean) · [复算](gln_boundary/results.json)。

[同一张网，哪些圆点能挪走？](gln_boundary/README.md) 由马凯提出问题与观测视角，OpenAI Codex 协助推演、形式化与核验。

## 九个子附录

| 目录 | 衔接主线与课题 | 核心结论 | 状态与边界 | 复核脚本 |
|---|---|---|---|---|
| [chromatic_trees_higher_order_hankel/](chromatic_trees_higher_order_hankel/README.md) | `观测与四色 / 算术与观测` · 树色高阶 `Spray` 变分相消、$4\times 4$ Hankel 行列式秩盲区与[后续攻关计划书](chromatic_trees_higher_order_hankel/CONTINUATION_PLAN.md) | 在 Lean 4.36.0（纯 `Mathlib`，3,578 行）中完整形式化任意交换环上中心化子森林自由矩算子零阶距离全相消（`probe_zero_eq_plainShape`）、一阶 `Overlay` 对消（`Matched.zero`）、截断 `Jet1`/`Jet4` 环上 $n=19$ 与 $n=24$ 跨骨架及三通道全湮灭对的一阶分离、$n=24$ 同枢纽非反演间隙对前三阶恒零而四阶 `[t⁴]` 精确相消为 $-3\det[\mu_{i+j}]_{0\le i,j\le 3}$（`syzygyHankelPath6_24_t0_t3_cancel_and_t4_hankel_det`），以及 4 点 Vandermonde 平方分解与 $\le 3$ 态调色板恒零盲区定理（`hankelMatrix4_three_point_zero`）；附直径 8、六分支与一般 Stanley 猜想后续分阶段形式化计划书 | 独立 `Mathlib` 定理零 `sorry`、零警告编译通过（标准三公理 `[propext, Classical.choice, Quot.sound]`）；配套 38 模块 $n\le 18$ 全树闭环归档于 `das-mathpy-universal-toolkit`，不含未验收题面源码或私密回执 | [check_chromatic_trees_hankel.py](chromatic_trees_higher_order_hankel/check_chromatic_trees_hankel.py) |
| [gln_boundary/](gln_boundary/README.md) | 观测与四色 · 两侧共同读数与整数方向 | 固定内部时一般接缝与真实空面的最坏新增点数分别为 $2k-3$、$k$，内部可调时能把森林上的点同时挪走。两侧共同空间的维数等于共同可实现词数 | Lean 4.36.0，另在 4.34.1 复编上游 RowCut 及前置共 51 个模块。任意无桥平面三价网的无条件非零构造仍待解决 | [check_seam.py](gln_boundary/check_seam.py) |
| [hc_cocharacter_apartment/](hc_cocharacter_apartment/README.md) | `算术与观测` · Harish-Chandra 余特征抛物滤过与超度量公寓校准 | 在 Lean 4.36.0（纯 `Mathlib`，1,831 行）中完整形式化一般非平凡赋范域闭子群内矩阵余特征权滤过保持等价于 $s \to 0$ 共轭收缩 Levi 极限收敛及同滤过共轭，超度量赋范域下由外幂复合子式（Cauchy–Binet）与紧集范数界提取渐近 Cartan 斜率极限、恢复置换整数余特征与 Bruhat–Tits 公寓紧致群校准（`hc_cocharacter_filtrations_apartment`），并形式化低宇宙检验代数退化为 `Subsingleton` 的基数阻碍定理（`torus_injectivity_vacuous_of_no_embedding`） | 独立 `Mathlib` 定理零 `sorry` 编译通过（标准三公理）；$\mathbb{Q}$ 抛物滤过共轭与 $\mathbb{Q}_5$ 精确 Cartan 子式赋值斜率校准通过 | [check_hc_apartment.py](hc_cocharacter_apartment/check_hc_apartment.py) |
| [ring_threshold_zero_sum/](ring_threshold_zero_sum/README.md) | `观测与四色 / 算术与观测` · 环编辑代价临界分界、无冲突零和超盒与 Zariski 拉回 | 在 Lean 4.36.0（纯 `Mathlib`）中独立形式化环编辑线性代价与截断几何尾和的精确整数临界分界 $k \le br + 2$ 及全参数域严格非退化（`edited_ring_cost_threshold`、`edited_ring_cost_ne`）、双极性边向下封闭冲突排除迫使轴对齐盒存在精确零和点（`conflict_free_zero_sum_box`），以及交换半环多元多项式仿射态射保持 `MvPolynomial` 零点理想闭包（`mvPolynomial_zariski_pullback`） | 独立 `Mathlib` 定理零 `sorry` 编译通过（标准三公理）；19,600+ 组精确有理数参数与双极性超盒复算全部通过 | [check_ring_zero_sum.py](ring_threshold_zero_sum/check_ring_zero_sum.py) |
| [gln_observation_toolkit/](gln_observation_toolkit/README.md) | `星汉全谱系` · `gln` 观测工具箱与超大规模 Lean 4 技术图谱 | 对 `makai891124-prog/gln`（129,497 个 `.lean` 文件、3,858 条定理、证明层零 `sorry`）完成全仓审计，提取并在 Lean 4.36.0（纯 `Mathlib`）中独立形式化五大核心定理：无预设度量幂次比较对数标定（`mul_log_eq_mul_log_of_pow_le_pow`）与张量幂技巧、群拟同态换位子/共轭缺陷界与 `PlaneNet` 颜色跳变上界、四角平面方形网络横纵双切口配分恒等（`rowCut_horizontal_eq_vertical`）、超可加 `CatZeroCone` 的 Gram 范数饱和欧氏平坦子锥刚性（`exists_isFlat_of_norm_sq_le`），以及精确整数矩阵 Jordan–Wigner 费米子反对易（CAR）；附 18+ 开源项目对接矩阵与 5 项超大规模 Lean 4 工程技术 | 独立 `Mathlib` 定理零 `sorry`、零警告编译通过（标准三公理）；5 项精确有理数/整数矩阵复算全部通过 | [check_gln_toolkit.py](gln_observation_toolkit/check_gln_toolkit.py) |
| [chromatic_boundary_kempe/](chromatic_boundary_kempe/README.md) | `观测与四色` · 树色对称归约与双色 Kempe 链 | 在 Lean 4.36.0（纯 `Mathlib`）中形式化双色交替连通迫使无不动点对合唯一划分全图边集（`kempe_alternating_unique_edge_partition`）、跨边界取补对称性（`frontier_compl`）、$2/3$ 连通边界多项式（`connectedBoundaryPoly`）与均匀有根积同构提升（`rootedProductLiftIso`）；配套穷举 $2 \le n \le 8$ 全部 47 棵非同构树、$b=2,3$ 等分印记反演与 Kotzig 循环完美一因子分解 | 独立 `Mathlib` 定理零 `sorry` 编译通过（标准三公理 `[propext, Classical.choice, Quot.sound]`）；关联平台任务提交独立维护，不含私密回执 | [check_chromatic_boundary.py](chromatic_boundary_kempe/check_chromatic_boundary.py) |
| [frobenius_spectral_window/](frobenius_spectral_window/README.md) | `算术与观测` · 局部谱预算与奇偶折叠级数 | 在 Lean 4.36.0（纯 `Mathlib`）中证明等距特征值单位模（`isometry_eigenvalue_norm_one`）、局部 Weil–Deligne 酉自对偶单值块两端权消去与 $q^{1/2}$ 谱窗口上界（`unitary_self_dual_spectral_bound`、`unramified_strict_spectral_gap`），以及二次对偶形式幂级数的奇偶 Euler 因子消去与偶次折叠系数支配（`koszul_even_fold_coeff_ge`） | 独立 `Mathlib` 定理零 `sorry` 编译通过（标准三公理）；复算涵盖前 10 个素数局部单值块与 $E_8$ 极小幂零锥前缀 | [check_frobenius_spectrum.py](frobenius_spectral_window/check_frobenius_spectrum.py) |
| [bsd_galois_twist/](bsd_galois_twist/README.md) | `算术与观测` · `bsd` 伽罗瓦扭转换轴分析 | 在 Lean 4.36.0 中完整证明条件归约 `BlockRebuildTheoryFixed → ¬ BlockInitialTheoryFixed`（揭示 `scriptBopIntegralAt` 与 `guardFixed` 的伽罗瓦扭转错位） | 完整 Lean 条件归约（零 `sorry`，标准三公理）；不构成任一方的无条件证伪或平台裁决 | [check_d4_twist.py](bsd_galois_twist/check_d4_twist.py) |
| [triangle_f2_diamonds/](triangle_f2_diamonds/README.md) | `算术与观测` · 有限素数 $\mathbb{F}_2$ 零空间与菱形分解 | 精确刻画 $N = 16814$ 前 166 素数的 $\mathbb{F}_2$ 四维零空间与 16 原子直方图，建立三色对称原子-`0` 菱形分解、Hall 容量二分与 4 比特 König 相变门槛，并给出 `L1` 求解与 Lean 导出管线 | 代数恒等式与 `L1` 层（$K_4$-free、`geom_l1 = 0`、`xor_l1 = 0`）可稳定复现；`L2` 层完整 175 行证书仍开放 | [check_f2_diamonds.py](triangle_f2_diamonds/check_f2_diamonds.py) |

## 快速复核

从仓库根目录运行（仅需 Python 3.10+ 标准库）：

```sh
python -X utf8 reductions/2026/check.py
```

如需复核 C++20 `L1` 求解器自测（需 `g++`）：

```sh
g++ -O3 -std=c++20 -Wall -Wextra -pthread reductions/2026/triangle_f2_diamonds/diamond_l1_solver.cpp -o /tmp/diamond_l1_solver
/tmp/diamond_l1_solver --l1-self-test
rm -f /tmp/diamond_l1_solver
```

各独立 Lean 4.36.0 模块（`ChromaticTreesHigherOrderHankel.lean`、`SeamAudit.lean`、`HcCocharacterApartment.lean`、`RingThresholdZeroSum.lean`、`GlnObservationToolkit.lean`、`ChromaticBoundaryKempe.lean`、`FrobeniusSpectralBound.lean`、`ImpliesNotInitialFixed.lean`）的依赖配置与 `lake env lean` 复编说明见对应子目录 `README.md`。

## 证据边界与许可

- 本附录**不包含**任何未获平台正式验收的 `Conjectures.*` 题目提交源码、**不包含** `sorry` 占位文件、也**不包含**任何平台私密回执、令牌或上传地址。
- 原创 Lean 证明、Python/C++ 程序与导出脚本按仓库根目录 [MIT License](../../LICENSE) 开源；原创说明文档按 [CC BY 4.0](../../LICENSE-DOCS.md) 开源。
- 第三方结构理论与上游命题定义按各自原始许可注明出处（包括 [`makai891124-prog/gln`](https://github.com/makai891124-prog/gln) / `constantterm/gln` Apache License 2.0、Shuhao Yan 树色对称归约理论 MIT License，以及 [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) Apache License 2.0），详见各子目录说明与文件头注释。
