# `gln` 开源项目（`makai891124-prog/gln`）数学素材与超大规模 Lean 4 工程技术提取图谱

> **上游来源与许可归属**：本目录提取自用户 fork 仓库 [`makai891124-prog/gln`](https://github.com/makai891124-prog/gln)（上游 `constantterm/gln`，**Apache License 2.0**）。本目录移植的 Lean 4.36.0 纯 `Mathlib` 形式化代码（`GlnObservationToolkit.lean`）保留上游 Apache-2.0 版权与许可声明；独立复算脚本（`check_gln_toolkit.py`）与技术映射图谱遵循星汉计划仓库主许可（文档 CC BY 4.0，代码 MIT / Apache-2.0 兼容）。

---

## 一、`gln` 全仓审计总览

对 `makai891124-prog/gln` 全量浅克隆后的自动化清点与公理/占位符审计结果如下：

| 指标 | 实测数值 | 说明 |
|---|---:|---|
| Lean 源文件总数 | **129,497 个 `.lean` 文件** | 总源码体积 **1,237.76 MB（1.24 GB）** |
| 工具链版本 | `leanprover/lean4:v4.34.1` | 搭配 Mathlib v4.28 兼容层 `ForMathlib/Compatibility02/` |
| 顶层校验协议 `comparator.json` | **3,858 条顶层定理** | `challenge_module: "Challenge"`, `solution_module: "Results.All"` |
| 允许公理集 | `propext`, `Quot.sound`, `Classical.choice` | 仅标准三大经典公理，零自定义公理 |
| 证明文件 `sorry` / `admit` / `axiom` 数 | **0 / 0 / 0** | 全部 **129,496 个证明文件**零 `sorry`、零 `admit`、零 `native_decide`、零 `bv_decide`（仅单一规格书 `Challenge.lean` 含命题占位 `:= sorry`） |
| 通用可移植基础库 `ForMathlib/` | **767 个独立文件** | 不绑定特定猜想命名空间，可直接移植至 Lean 4.34–4.36 项目 |

### 15 大顶层数学模块规模分布

| 顶层目录 | `.lean` 文件数 | 核心数学内容 |
|---|---:|---|
| `AnabelianGeometry/` | 42,847 | 远阿贝尔几何、基本群重构与算术曲线恢复 |
| `GaussianModel/` | 26,908 | 高斯格点场、四元数代数自守形式（`QuaternionForms/`: 874 文件）、Bruhat–Tits 树与墙反射 |
| `ArtinConjecture/` | 24,666 | Artin $L$-函数解析延拓与伽罗瓦表示 |
| `AutomorphicForms/` | 7,839 | $GL_n$ 自守表示、Whittaker 模型与局部-整体相容性 |
| `Functoriality/` | 6,318 | 朗兰兹函子性提升与迹公式谱展开 |
| `AbcConjecture/` | 5,183 | 离散观测通道分割、行切口路由网络（`DiagonalArgument/`: 980 文件）、Hadamard 赋格（`Foundations/`: 2,039 文件） |
| `Reciprocity/` | 5,016 | 互反律与伽罗瓦-自守桥接 |
| `AlgebraicGeometry/` | 2,747 | 概形、平展上同调与形式模空间 |
| `AbelianVarieties/` | 2,470 | 阿贝尔簇、高维周期与高阶高函数 |
| `Results/` | 1,742 | 面向 `Challenge.lean` 的 3,858 条定理总汇导出层 |
| `Motives/` | 1,235 | 纯/混合母题与张量范畴实现 |
| `ZilberPink/` | 939 | 非典型相交、o-极小计数与刚性判据 |
| `ForMathlib/` | 767 | 熵瓶颈、曲面图 `PlaneNet`、量子控制、`CatZeroCone`、BCH 级数、球函数、筛法与兼容层 |
| `PCurvature/` | 659 | 微分算子 $p$-曲率与代数可积性 |
| `PadicHodgeTheory/` | 160 | $p$-进 Hodge 周期环、Weil–Deligne 表示与弱容许牛顿斜率 |

---

## 二、面向「星汉计划」与名下全部开源项目的六大数学素材簇

### 素材簇 1：无预设度量的尺度涌现、离散观测熵瓶颈与行切口网络（对接星汉计划第一册/第九册 &「观测与四色」）

- **`gln` 源路径**：
  - `ForMathlib/Analysis/TensorPowerTrick.lean`
  - `ForMathlib/Entropy/{Basic,Uniform,Bounds,MethodOfTypes}.lean`
  - `ForMathlib/Circuit/{Basic,Encodings,Family,Simulator,StraightLine}.lean`
  - `AbcConjecture/Foundations/DiagonalArgument/Splitting/{CountingObservablesBits,CrossingRouterGadget/RowCut,FourWordCrossing}.lean`
- **提取核心定理**：
  1. **幂次比较对数尺度标定（`mul_log_eq_mul_log_of_pow_le_pow`）**：不预设任何连续度量或实值长度，仅从离散单元复用幂次序比较（$M^k \le N^j \Rightarrow k a \le j b$ 且反向保序）唯一导出加性对数标度比 $a \log N = b \log M$；配合陶哲轩张量幂技巧 `le_of_forall_pow_le_pow_mul_exp`（吸收亚指数开销 $\exp(c + d \log(n+1))$），为**星汉计划第一册「从辨别到欧氏几何」的无预设度量标度公理**提供零公理形式化底座。
  2. **离散观测熵次模瓶颈（`Discrete.entropy_pair_add_entropy_le` / `entropy_le_of_factorsThrough`）**：当联合观测或未来演化 $Z$ 分解通过两个切口摘要 $X, Y$ 时，严格满足 $H(X, Y) + H(Z) \le H(X) + H(Y)$；在 $L^1$ 预算受限几何编码下满足 `Uniform.entropy_le_of_expect_abs_le`。
  3. **四角平面方形网络横纵双切口分解（`RowCut` + `prod_sum_diag`）**：证明四角平面网络按水平切口（`row = true`）与垂直切口（`row = false`）对两条切线端口表求积再求和给出严格相等的全局配分函数，且可将对角平方项与非对角交叉项精确分离（`prod_sum_diag`），可直接复用于**「观测与四色」有界切口端口表转移矩阵**与**第九册多体纠缠边界容量界**。

### 素材簇 2：`PlaneNet` 组合曲面图、二元自由群平面面重构与 Brooks 拟同态亏格边数界（对接「观测与四色」主线）

- **`gln` 源路径**：
  - `ForMathlib/Combinatorics/SurfaceMap/{Defs,Basic,Contraction,Division,EdgeBound,PlanarityTest,SpanningTreeWalk}.lean`
  - `ForMathlib/Combinatorics/SymmDiffClosed.lean`
- **提取核心定理与新机制**：
  1. **纯非交换自由群平面性判据（`PlaneNet.exists_hasFaces`）**：不依赖连续拓扑嵌入或欧拉示性数三角剖分，仅将边界回路投射至二元非交换自由群 `FreeGroup Bool`（利用非平凡自由群中心平凡 `FreeGroup.center_eq_bot_of_nontrivial`），只要边界词值 `wordValue ψ w = 1`，即用前缀首次回访 `F i := Nat.find (wordValue ψ (w.take ·) = wordValue ψ (w.take i))` 构造出嵌套平面面族 `HasFaces`！
  2. **Brooks 颜色跳变拟同态亏格边数界（`isQuasimorphism_surplus` & `GenusLE.card_le`）**：在飞镖自由群 `FreeGroup E` 上定义相邻颜色跳变盈余 $\mathrm{surplus}(g) = c(g^{-1}) - c(g)$，证明其为缺陷 $D = 3$ 的对称群拟同态（换位子缺陷 $\le 3D$，共轭缺陷 $\le 2D$），纯代数推出亏格 $\le \gamma$ 曲面图界 $\#T \le 10 \#U + 12 \gamma$。该路线直接跳过传统平面图拓扑同调形式化瓶颈，为 `four-color/` Kempe 链与平面子式归纳提供极短的 Lean 4 实现路径。
  3. **$\mathbb{F}_2$ 对称差封闭集族 $2^k$ 界（`SymmDiffClosed.lean`）**：与本仓 `reductions/2026/triangle_f2_diamonds/` 形成直接互补。

### 素材簇 3：`CatZeroCone` 平坦子锥刚性、赋格 Lovász 滤过与 Bruhat–Tits 建筑（对接 `finite-simple-group-obstruction-forcing` & COTG v2.0）

- **`gln` 源路径**：
  - `ForMathlib/CatZeroCone/{Basic,Associativity,Busemann,Flat, Linear,Product}.lean`
  - `ForMathlib/ValuedLattice/RealFiltration/{Basic,Completion,Lovasz,Metric,Submodular,Ultralimit}.lean`
  - `ForMathlib/NumberTheory/Buildings/{Defs,Basic,Theorems,MoyPrasad,Gauge,Orthogonal}.lean`
- **提取核心定理**：
  1. **Gram 范数饱和迫使欧氏平坦子锥刚性（`exists_isFlat_of_norm_sq_le`）**：在任意满足中点凹性（Alexandrov 内积超可加 $\langle z, x \mathbin{\dot{+}} y \rangle \ge \langle z, x \rangle + \langle z, y \rangle$）的 `CatZeroCone` 中，只要上界元 $s$ 满足 $\forall z, \sum_i \langle u_i, z \rangle \le \langle s, z \rangle$ 且 $\|s\|^2 \le \sum_{i,j} \langle u_i, u_j \rangle$，所有分量 $u_i$ 必然落在同一欧氏平坦子锥 `IsFlat (centre {s} C)` 中；一旦出现三脚架 $T_3$ / $M_3$ 分支（负曲率扇区拼接），严格超可加缺口立刻涌现。这正是 **`COTG v2.0` 与星汉第一册“欧氏平坦标定 $\leftrightarrow$ 分支负曲率阻碍”相变**的精确形式化判据！
  2. **Bruhat–Tits 建筑分解与 Moy–Prasad 李代数滤过（`exists_apartment`, `cartan_decomposition`, `iwahori_bruhat_decomposition`, `moyPrasadLie_antitone`）**：可直接支撑局部约化群建筑与有限单群局部阻碍项目。

### 素材簇 4：量子控制秩判据、BCH 收敛级数、精确整数费米子 CAR 与四元数算子（对接量子模拟与超复数 AGI 仓库群）

- **`gln` 源路径**：
  - `ForMathlib/Operators/QuantumControl/{Basic,GeneratedAlgebra,RankCondition}.lean`
  - `ForMathlib/Algebra/CampbellHausdorff/`（12 个文件）
  - `ForMathlib/Combinatorics/{CreationAnnihilationOperators,IdentityTensorDecomposition}.lean`
  - `GaussianModel/QuaternionForms/`（874 个文件）与 `ForMathlib/LinearAlgebra/{CayleyTransform,UnitaryFactors,PositiveForm}.lean`
- **提取核心定理**：
  1. **无流形坐标卡的酉群量子可控性定理（`QuantumControl/RankCondition.lean`）**：仅用 20 行实体积测度与可数门序列单射矛盾（`MeasureTheory.countable_of_injOn`）证明生成李代数满秩即蕴含酉群可达集等于全连通群（Jurdjevic–Sussmann 定理），可直接赋能 `das-quantum-advantage`、`hyperssm-massive-qsim`、`quat-qft-sim`。
  2. **精确整数矩阵 Jordan–Wigner 费米子升降算子（`Fermion.ladderOperator_anticomm`）**：在 $\mathbb{Z}$ 矩阵上无舍入验证正规反对易关系 $\{c_\mu^{(b)}, c_\nu^{(b')}\} = \delta_{\mu\nu}\delta_{b \ne b'} I$ 与转置对偶 $(c_\mu^+)^T = c_\mu^-$，通过 `Int.castRingHom R` 一键提升至任意环 $R$（含四元数环、有限域 $\mathbb{F}_p$、复矩阵环），服务 `quat-qec-sim` 与量子多体模拟。
  3. **Banach 代数 Baker–Campbell–Hausdorff–Dynkin 收敛界（`norm_bch_le`, `exp_adL_apply`）**与**四元数自守树/Cayley 酉参数化**：直接赋能 `H2Q-Evo`、`H2Q-Transformer`、`das-hypercomplex-matrix-agi` 中的流形酉演化层稳定性证明。

### 素材簇 5：球函数 Satake–Hecke、Strassen 张量渐近谱、紧李群 Weyl 积分与解析筛法（对接「算术与观测」与数论仓库群）

- **`gln` 源路径**：
  - `ForMathlib/NumberTheory/{SphericalFunctions,LargeSieve,ExplicitFormula,ZeroFreeRegion,Perron}/`
  - `ForMathlib/AsymptoticSpectrum/Tensor/`（5 个文件）
  - `ForMathlib/Analysis/WeylIntegration/`（7 个文件）与 `ForMathlib/Lie/CompactGroups/`（18 个文件）
  - `PadicHodgeTheory/PeriodRings/{WeilDeligne,WeakAdmissibilitySlopes}.lean`
- **提取核心价值**：
  - `AsymptoticSpectrum/Tensor/` 的 Strassen 张量渐近谱与对数质量序 `LogMassLE` 直接对应星汉计划 [`arithmetic/r26atg.md`](../../../arithmetic/r26atg.md)（算术张量几何）的容量单调性与谱点刻画；
  - `LargeSieve` / `ExplicitFormula` / `ZeroFreeRegion` / `SphericalFunctions` 直接扩充 `goldbach-verified-lean4-proofs` 与 `reductions/2026/frobenius_spectral_window/` 的算术谱窗口工具链；
  - `WeylIntegration` 与 `Lie/CompactGroups` 直接服务紧李群伴随不变量与朗兰兹桥接形式化。

---

## 三、用户全开源项目矩阵（18+ 仓库）精确对接表

| 目标开源项目（`makai891124-prog/*`） | 可直接复用的 `gln` 模块 | 落地用途 |
|---|---|---|
| `Xinghan-Project`（第一册/第九册/观测基础） | `TensorPowerTrick`, `Entropy/*`, `CatZeroCone/Flat`, `RowCut` | 无预设度量对数标度涌现、切口次模熵瓶颈、欧氏平坦 vs 分支相变 |
| `Xinghan-Project`（`four-color/` 观测与四色） | `SurfaceMap/{PlanarityTest,EdgeBound,Contraction}`, `SymmDiffClosed`, `RowCut` | 自由群平面面重构、Brooks 拟同态边数界、四角切口端口表分解 |
| `Xinghan-Project`（`arithmetic/` 算术与观测） | `AsymptoticSpectrum/Tensor`, `SphericalFunctions`, `PadicHodgeTheory`, `LargeSieve` | 算术张量几何 Strassen 谱、Frobenius/Weil–Deligne 斜率与筛法窗口 |
| `finite-simple-group-obstruction-forcing` | `Buildings/{Theorems,MoyPrasad}`, `ValuedLattice/RealFiltration/Lovasz`, `CatZeroCone` | 局部约化群 Bruhat–Tits 建筑公寓、Lovász 次模滤过与平坦阻碍 |
| `goldbach-verified-lean4-proofs` | `LargeSieve`, `ExplicitFormula`, `ZeroFreeRegion`, `Perron`, `Lie/CompactGroups` | 筛法主项/余项显式常数、零点无分布区与李代数/群表示不变量 |
| `das-distinction-foundations` | `Entropy/{Basic,MethodOfTypes}`, `Circuit/*`, `TensorPowerTrick` | 区分公理到香农熵/类型方法（Method of Types）与电路复杂度下界 |
| `das-quantum-advantage` / `hyperssm-massive-qsim` | `Operators/QuantumControl/RankCondition`, `IdentityTensorDecomposition`, `CreationAnnihilationOperators` | 量子门完备可控性秩判据、张量网络键维横切分解、费米子精确算子 |
| `quat-qft-sim` / `quat-qec-sim` | `GaussianModel/QuaternionForms/*`, `CreationAnnihilationOperators`, `CayleyTransform` | 四元数相位旋转、稳定子/费米子整系数无误差编码与酉保持更新 |
| `H2Q-Evo` / `H2Q-Transformer` / `h2q_project` / `das-hypercomplex-matrix-agi` | `Algebra/CampbellHausdorff/*`, `LinearAlgebra/{CayleyTransform,UnitaryFactors,PositiveForm}` | 超复数/酉李群流形训练的 BCH 截断误差界与 Cayley 酉因子分解 |
| `das-mathpy-universal-toolkit` | 本目录 `check_gln_toolkit.py` 对应的 5 类精确算法 | 有理数/整数精确验证张量幂夹逼、群拟同态缺陷、RowCut 与 CAR 矩阵 |
| `das-self-evolving-orchestrator` | `comparator.json` + `Challenge.lean` + `lakefile.toml` 分层架构 | 多智能体自动定理证明的冻结命题隔离、分层构建调度与公理审计闭环 |

---

## 四、从 `gln`（12.9 万文件 / 1.24 GB）提炼的 5 项超大规模 Lean 4 工程技术

1. **Lean 4 模块系统私有声明裁剪（`module` + `public import` + `@[expose] public section`）**
   - `gln` 在数万个子模块顶部启用 Lean 4 模块系统封装，使内部辅助引理不写入传递 `.olean` 符号表，显著降低深层依赖图的类型检查内存占用与命名冲突。
2. **单文件万行级环境缓存分段重置宏（`Challenge.lean:14-18` `elab "new_file"`）**
   - `Challenge.lean` 长达 **37,780 行（1.93 MB）**；通过在逻辑段落之间执行 `modifyEnv` 清空 `auxLemmasExt`、`Match.matcherExt` 与 `sparseCasesOnCacheExt`，彻底消除单大文件内模式匹配辅助引理表的二次方膨胀：
     ```lean
     elab "new_file" : command => Lean.Elab.Command.liftCoreM <| Lean.modifyEnv fun env =>
       env |> Lean.Elab.Term.auxLemmasExt.modifyState (fun _ => {})
           |> Lean.Meta.Match.Extension.matcherExt.modifyState (fun _ => {})
           |> Lean.Meta.sparseCasesOnCacheExt.modifyState (fun _ => {})
     ```
3. **跨版本工具链漂移集中隔离层（`ForMathlib/Compatibility02/`）**
   - 将 Lean 4.34 / Mathlib API 变动全部收敛于 16 个极小垫片文件（如 `macro "later_mathlib"` 与按 `Lean.version.minor` 条件注册的 `@[tactic ..., no_fallback]` 宏），升级工具链时无需改动 12.9 万个业务证明文件。
4. **拓扑分层并行构建库切片（`lakefile.toml` `s0_L0 .. s17_L0`）**
   - 按依赖 DAG 拓扑高度切分为多个 `[[lean_lib]]` 层级切片，统一配置 `maxHeartbeats = 4000000`、`maxSynthPendingDepth = 3`、`synthInstance.maxHeartbeats = 400000` 与 `weakLeanArgs = ["--tstack=400000"]`，避免单体大库构建时的调度阻塞与线程栈溢出。
5. **冻结规格书与实现解耦的外部内核重放协议（`comparator.json`）**
   - 将含 `:= sorry` 的冻结目标全部固定于单一只读规格文件 `Challenge.lean`，实现层 `Results.All` 完全独立演化，最终由外部内核比较器按定理签名逐条核对并强制 `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`。这与 Goldbach `leck` 验真协议及 `das-self-evolving-orchestrator` 的防作弊验收架构完全同构。

---

## 五、本目录可运行与可编译产物清单

| 文件 | 类型 | 内容与核验命令 |
|---|---|---|
| [`GlnObservationToolkit.lean`](./GlnObservationToolkit.lean) | Lean 4.36.0 (`Mathlib`) | 零 `sorry`、仅依赖三大标准公理的五大核心定理形式化（`mul_log_eq_mul_log_of_pow_le_pow`、`le_of_forall_pow_le_pow_mul_exp`、`IsQuasimorphism.le_mul_commutator_list`、`changes_append`、`prod_sum_diag`、`rowCut_horizontal_eq_vertical`、`SuperadditiveCone.exists_isFlat_of_norm_sq_le`、`Fermion.ladderOperator_anticomm`、`Fermion.transpose_create_mul`） |
| [`check_gln_toolkit.py`](./check_gln_toolkit.py) | Python 3.10+（纯标准库） | 五大提取结构的精确算术/矩阵复算脚本（运行 `python3 -X utf8 reductions/2026/gln_observation_toolkit/check_gln_toolkit.py`） |
| [`README.md`](./README.md) | 技术图谱文档 | `gln` 全仓审计、六大数学素材簇、18+ 开源项目对接矩阵与 5 项超大规模 Lean 4 工程技术说明 |
