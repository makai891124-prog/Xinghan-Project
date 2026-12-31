# 色树重构与高阶对称相消后续攻关计划书

**星汉计划 · 树色对称函数三大开放问题（直径 8 重构、六分支重构、一般 Stanley 树同构猜想）后续形式化执行蓝图**

版本：2026 年 12 月基线版 · 适用环境：`leanprover/lean4:v4.36.0` + `Mathlib v4.36.0`

---

## 一、已完成开源基线与精确最小缺口总览

### 1.1 已完成并开源的两层成果体系

围绕树色对称函数（Chromatic Symmetric Function, CSF，等价于全部生成子森林连通分量大小多重集剖面）的最后三个开放问题，前期攻关已完成两层严格零 `sorry`（仅依赖标准公理 `[propext, Classical.choice, Quot.sound]` 或字面零公理 `[]`）的开源基线：

1. **星汉计划纯 `Mathlib` 高阶对称相消与 Hankel 秩盲区模块**（本目录 [ChromaticTreesHigherOrderHankel.lean](ChromaticTreesHigherOrderHankel.lean) 与 [check_chromatic_trees_hankel.py](check_chromatic_trees_hankel.py)）：
   - 建立任意交换环 $R$ 上中心化生成子森林自由矩算子 `mom μ (probe μ t a)`、零阶悬臂与细分间隔全相消定理 `probe_zero_eq_plainShape`、一阶 `Overlay` 背景自动对消定理 `Matched.zero`，以及可计算列表同构桥 `listMom_listProbe_eq_mom_probe`；
   - 建立截断 1-Jet（`Jet1 R`）与 4-Jet（`Jet4 R`）环上的四级相消与分离层级，完整证明 $n = 19$ 同骨架双通道屏障、$n = 24$ 跨骨架屏障与 $n = 24$ 三通道同时全湮灭对在 `[t¹]` 处精确分离，且 $n = 24$ 最强碰撞对 `syzygyHankelPath6_24` 满足 `[t⁰] = [t¹] = [t²] = [t³] = 0` 及 `[t⁴] = -3 * (hankelMatrix4 μ).det`；
   - 证明 $4 \times 4$ Hankel 矩矩阵的 4 点加权 Vandermonde 平方分解 `hankelMatrix4_four_point_vandermonde`、**秩 $\le 3$ 调色板盲区定理 `hankelMatrix4_three_point_zero`** 与 4 点有理调色板严格正定性 `hankelMatrix4_four_point_pos`。

2. **配套锁定环境 38 模块前沿库与大规模复算档案**（已开源于 [`makai891124-prog/das-mathpy-universal-toolkit`](https://github.com/makai891124-prog/das-mathpy-universal-toolkit) 之 `frontier_formalizations/chromatic_trees_24h/` 与 `lean/M39..M41`）：
   - **38 个连通 Lean 4.36.0 模块（`190,246` 行，`2,492` 条定理与引理，零 `sorry`）**：将直径 8 树、六分支树与一般有限树 Stanley 同构猜想**统一无条件形式化闭合至全部 $n \le 18$ 有限自由树**（累计 `225,212` 棵非同构无标号树，含 $n = 18$ 单阶全部 `123,867` 棵自由树、`31,795` 棵直径 8 树、`7,722` 棵六分支树与 `283` 棵子立方七分支树），并闭合任意阶 `Topology6.fiveStar`（$K_{1,5}$ 骨架）六分支树、任意阶 $\le 8$-核直径 8 树及等分细分/有根积归纳闭包 `InClosedUnrootedBase19`；
   - **非循环双向最小缺口归约（`T ↔ C` 与 `T → C`）**：在不改动原题任何量词的前提下，证明三大原题分别等价于下表中的精确最小缺口命题；
   - **超大规模零反例计算审计**：
     - 全自由树双物种 Hopf-自旋多项式 $M3_T(u_1, u_2, y)$ 穷举至 $n \le 24$（累计 **`63,262,464` 棵自由树**）：**`0` 碰撞**；
     - 六分支树 `(Grid.tally × Spin.indist)` 流式审计至 $18 \le n \le 24$（累计 **`19,750,211` 棵规范六分支树**）：$18 \le n \le 23$ 零碰撞，$n = 24$ 首次出现 `5` 对双通道碰撞（其中 `3` 对连同 `Percolation.score` 三通道同时全湮灭），**全部 `5` 对均已被本目录高阶 `Spray.probe` 的 `[t¹]` 或 `[t⁴]` 精确分离**；
     - 直径 8 树三态 `centerCore`（$g \neq 0$）穷举至 $9 \le n \le 23$（累计 **`3,482,223` 棵直径 8 树**，含 $19 \le n \le 23$ 的 **`3,125,752` 棵 $|V_{\text{core}}| \ge 9$ 树**）：**所有非 Proper（含裸内点）直径 8 树上碰撞数为 `0`**！仅有的 `4` 组碰撞全部为已被既有定理覆盖的 Proper 树。

### 1.2 三大开放计划的精确最小缺口边界表

| 攻关计划编号与目标 | 已无条件闭合范围（`0 sorry`） | 待攻克精确最小缺口 $C$（已证 $T \leftrightarrow C$） | 核心代数突破口 |
|---|---|---|---|
| **计划一**：直径 8 树重构（`Diameter-8 Reconstruction`） | $n \le 18$ 全部直径 8 树；任意阶 $|V_{\text{core}}| \le 8$ 直径 8 树；全部 Proper（`AllLeafy`）、毛虫树、MI-Proper、$m_{\text{split}} \ge 3$、等分细分、有根积及均匀 $k$-加权 Proper 树 | `MinimalGapDiameterEight19`：$n \ge 19$，$|V_{\text{core}}(T)| \ge 9$，至少含一个距唯一度量中心 $c_0$ 距离 $\le 3$ 的裸内点（$l_0(u) = 0$），$\operatorname{branchCount}(T) \ge 6$，$m_{\text{split}} \in \{1, 2\}$，商不可约 | 单中心三态 `centerCore`（$g \neq 0$）极点剥离 + `D7.Machine` 自由矩 `Hub` 级数提升 + 单中心 `Allocation` 多项式与高阶 `Spray` 破重根 |
| **计划二**：六分支树重构（`Six-Branching Reconstruction`） | $n \le 18$ 全部六分支树；任意阶 `fiveStar`（$K_{1,5}$）全族；任意阶 $|V_{\text{core}}| \le 8$ 六分支树；有根积闭包；非裸对称 `doubleFork` 锁等 | `MinimalGapSixBranching19`：$n \ge 19$，$8 \le \operatorname{diam}(G) \le |V_{\text{core}}(G)|$，$|V_{\text{core}}(G)| \ge 9$，落在其余 5 类非星骨架 `ResidualFiveSkeletonFrontier`（`fourFork / doubleFork / symFork / longFork / path6`） | 32 项零阶自由矩 $\Phi_0$ 锁定骨架与扇叶权重 + `[t¹..t⁴]` `Jet4` Hankel 行列式相消消解裸分叉与对称间隙 + `Patch.drop6` 射线消元 |
| **计划三**：一般 Stanley 树同构猜想（`Stanley Tree Isomorphism`） | $n \le 18$ **全部 `225,212` 棵有限树**；`InClosedUnrootedBase19` 无穷闭包；$\operatorname{diam} \le 7$；$\operatorname{branchCount} \le 5$；$m_{\text{split}} \ge 3$；等价归约至冠树母命题 `ProperCore 6 10 32` | `MinimalGapStanley19` / `ProperCore 6 10 32`：核心阶 $\ge 10$、分支点 $\ge 6$、总阶 $\ge 32$ 的全叶（Proper）不可约树（等价于冠树 $P = G \circ K_1$ 重构） | 冠树 $V_{\text{corona}}(t) = X + tX^2$ 在 $t = 0$ 提取边覆盖核心子森林生成函数 + 形式对数连通累积量相消 + $r \times r$ Hankel 秩递增滤过 |

---

## 二、高阶变分对称相消原理与统一技术底座

后续三项计划共享同一条代数主原理——**用自由矩环 $\mathbb{Q}[\mu_2, \mu_3, \dots][[t]]$ 上的截断 Jet 展开替代固定有限状态的传递矩阵求值**：

1. **有限状态通道为何必然出现代数合冲（Syzygy）**：
   - `Percolation`、`Spin.sum`（二态/三态传递矩阵）本质上是将自由矩序列 $\mu_k$ 特化为支撑在 $r \le 3$ 个特征权值上的指数和 $\mu_k = \sum_{a=1}^r w_a x_a^k$。
   - 由本目录已证定理 `hankelMatrix4_three_point_zero` 及其一般 $(r+1)\times(r+1)$ 推广，一旦两棵非同构树的子森林矩差值落入 $(r+1)$ 阶 Hankel 行列式理想（如 $n = 24$ Pair 1 的 $-3\det H_4(\mu)$），所有 $\le r$ 态传递矩阵读数在任意参数下恒同为零。
2. **自由矩 `Spray.probe` 如何天然穿透有限秩盲区**：
   - 由 `LeafSplit.Spray.measure`（已在上游 `Part04` 中对任意交换环 $R$、任意 $t \in R$、任意满足 $\mu_0 = 1, \mu_1 = 0$ 的序列 $\mu$ 证明），只要两棵树具有相同的普通色对称函数，则对**任意交换环 $R$、任意 $\mu$ 与任意 $t \in R$**，其 `mom μ (probe μ t T)` 严格相等！
   - 将 $(R, t)$ 取为截断 $m$-Jet 多项式环 $\mathbb{Q}[\mu_2, \mu_3, \dots][\varepsilon]/(\varepsilon^{m+1})$ 上的通用矩序列，无需选取任何具体调色板点数，即可逐阶提取 `[t⁰], [t¹], …, [tᵐ]` 的**精确多元多项式不变量**。

```mermaid
flowchart TD
    A["CSFEq(G, H) 普通色对称函数相等"] --> B["全生成子森林剖面 ForestProfile 相等"]
    B --> C["任意交换环 R 与中心化自由矩 μ 下 mom_μ(probe_μ(t, ·)) 恒等"]
    C --> D0["[t^0] 零阶 Steiner 自由矩 Φ_0<br/>全消去悬臂长与细分间隔，锁定枢纽基数与骨架主类"]
    C --> D1["[t^1] 一阶 Gleam / Overlay 线性通量<br/>消去零阶背景，分离悬臂分配、裸分叉跨骨架与三通道全湮灭对"]
    C --> D4["[t^2 .. t^k] 高阶 Jet-k 与 Hankel 行列式残差<br/>分离同枢纽非反演内部细分间隙 (-3 det H_4 等)"]
    B --> E["三态/多物种有根中心不变量 centerCore & Hub 自由矩级数<br/>锁定唯一度量中心 c_0 邻域深度-3 森林分配"]
```

---

## 三、专项攻关计划一：直径 8 树重构（`L-chromatic-trees-diameter-eight-reconstruction`）

### 3.1 核心现象与路线选择

直径 8 树具有**唯一的度量中心顶点 $c_0$**（所有叶子到 $c_0$ 的距离 $\le 4$，且至少有两个根分支高度恰为 $3$）。因此，一旦从 CSF 中恢复出以 $c_0$ 为根的深度 $\le 4$ 子树多重集 `M : Pool8`（每个元素 $s \in M$ 是高度 $\le 3$ 的有根树 `Shape 3`），整棵树即唯一重构。

**决定性计算证据**：
- 二态中心读数（$g = 0$）早在 $n = 13$ 即在含裸枢纽树上发生碰撞（`9 ≤ n ≤ 16` 共 `4` 组碰撞，`17 ≤ n ≤ 21` 迅速增至数百组）；
- 但在引入第三态耦合参数 $g \neq 0$ 后，对 $9 \le n \le 23$ 全部 **`3,482,223` 棵直径 8 树**（含 $19 \le n \le 23$ 全部 **`3,125,752` 棵 $|V_{\text{core}}| \ge 9$ 树**），三态 `centerCore x v y z g M` 在**全体非 Proper 直径 8 树上保持 `0` 碰撞**！仅有的 `4` 组碰撞全部是 Proper 树，而全部 Proper 直径 8 树已由上游 `DiameterSixAndProperEightPullback.2` 无条件解决！

因此，我们完全不需要面对双重心与度量中心偏离的图论分类，只需将已验收直径 7 证明（`DiameterSevenReconstruction/`）中的**双中心边分裂机器（`StateDegrees` + `Zero` + `Machine` + `Allocation`）单中心化到顶点 $c_0$**。

### 3.2 两阶段形式化分解与模块蓝图

#### 阶段 D8-A：单中心三态极点相消与深度-3 汇总参数 `(active3 M).sum` 恢复
- **新增模块建议**：`DiameterEightSingleCenterPole.lean`、`DiameterEightHubSeriesLift.lean`
- **精确数学步骤**：
  1. **从 CSF 提取三态单中心多项式 `centerCore`**：
     复用 `DiameterSevenReconstruction/StateDegrees.lean` 中的 `read_data`、`centre_values` 与 `rescale_injective`。注意直径 7 双中心边在直径 8 单中心下对应“在唯一中心 $c_0$ 处汇聚全体高度 $\le 3$ 分支 $s \in M$”，其局部传递向量乘积直接由中心度数与 $k$-叶剥离层生成函数给出。
  2. **单中心深度-3 森林恒等式**：
     类比 `EdgeSplit.lean` 的双边展开，在 $\mathbb{Q}[y][X]$ 中证明单中心合并恒等式：
     $$P_{\text{center}}(X, y; M) = X \cdot \operatorname{forest}_3(M) + \sum_{s \in M} \operatorname{exterior}_3(s), \qquad \operatorname{forest}_3(M) = \prod_{s \in M} \operatorname{forest}_2(s).$$
     在二态（$g = 0$）退化极限下合并低层项得到：
     $$Q_{\text{pooled}}(X, y; M) = \prod_{s \in M} \bigl(X \cdot \operatorname{forest}_2(s) + C(y)\bigr) + C(y) \sum_{s \in M} \operatorname{forest}_2(s).$$
  3. **极点剥离与自由矩 `Hub` 级数提升**：
     将 `Zero.lean`（在极点 $1 + x + g = 0$ 邻域按重数剥离叶子响应 $z = \frac{y(1+v)+g}{1+x+g}$）与 `Machine.lean` / `SeriesJoin.lean` 的自由矩级数提升从高度-2 分支推广一层至高度-3 分支，证明：对任意两棵满足 `CSFEq` 的 `MinimalGapDiameterEight19` 树，其汇总深度-3 活跃参数满足
     $$(\operatorname{active3} M_G).\operatorname{sum} = (\operatorname{active3} M_H).\operatorname{sum}.$$

#### 阶段 D8-B：单中心分支分配恢复（从 `(active3 M).sum` 到多重集 `M`）
- **新增模块建议**：`DiameterEightBranchAllocation.lean`、`DiameterEightComplete.lean`
- **精确数学步骤**：
  1. **单变量有理根/因式唯一分解（非重根主情形）**：
     由阶段 D8-A 已恢复汇总和 $\Sigma_1 = \sum_{s \in M} \operatorname{forest}_2(s)$（事实上在已知 $|M| = \deg(c_0)$ 时，$Q_{\text{pooled}}(X, y; M) - C(y)\Sigma_1 = \prod_{s \in M}(X \cdot \operatorname{forest}_2(s) + C(y))$ 直接给出了以 $\{-\operatorname{forest}_2(s)/y : s \in M\}$ 为根的多项式！）。
     利用 $\mathbb{Q}[y][X]$ 是唯一分解整环（UFD），直接从乘积 $\prod_{s \in M}(X \cdot \operatorname{forest}_2(s) + C(y))$ 唯一恢复全体分支的二层森林多项式多重集 $\{\!\{\operatorname{forest}_2(s) : s \in M\}\!\}$！
  2. **含裸内点（$l_0 = 0$）分支的内部子分支对位锁定**：
     当不同高度-3 分支 $s$ 具有互异的 $\operatorname{forest}_2(s)$ 时，结合阶段 D8-A 的三态导数残差 $\sum_{s \in M} \frac{\operatorname{exterior}_3^{(g)}(s)}{X \cdot \operatorname{forest}_2(s) + C(y)}$ 在各互异线性因子处的留数（Residue / 部分分式分解），逐个恢复每个分支 $s$ 的完整三态包络并调用已证高度 $\le 3$（对应直径 $\le 6$）重构定理唯一确定 $s$。
  3. **同 $\operatorname{forest}_2(s)$ 重根对称情形的高阶矩消解**：
     若若干分支共享同一个 $\operatorname{forest}_2(s)$，其在该重根处的留数给出这些同型槽位内部特征幂和 $\sum_{j=1}^m \xi_j^r$（$r = 1, \dots, m$）；由特征零域上的 Newton–Girard 幂和单射性（可复用既有 `Vieta` / `Multiset` 幂和恢复引理）唯一恢复各分支 $s$，最终导出 $M_G = M_H$ 与 $G \simeq_g H$。

> **关键简化提示**：注意上述步骤 B.1 中，一旦从阶段 D8-A 独立恢复出 $\sum_{s \in M} \operatorname{forest}_2(s)$（或等价地比较 $Q_{\text{pooled}}$ 的 $X^1$ 与 $X^0$ 项：当 $|M| = \deg(c_0) \ge 2$ 时，$Q_{\text{pooled}}(X, y; M) = X^d \prod \operatorname{forest}_2(s) + \dots + C(y)^{d-1}\bigl(X + \text{?}\bigr)\sum \operatorname{forest}_2(s) + C(y)^d$！等一等：看 $Q_{\text{pooled}}(X, y; M)$ 的 $X^1$ 系数恰为 $C(y)^{d-1} \sum_{s \in M} \operatorname{forest}_2(s)$，而 $X^0$ 项为 $C(y)^d + C(y)\sum_{s \in M} \operatorname{forest}_2(s)$！两者甚至无需额外消元就能直接同时读出 $d = |M|$、$\sum_{s \in M} \operatorname{forest}_2(s)$ 以及完整乘积 $\prod_{s \in M}(X\operatorname{forest}_2(s) + C(y))$！）。在立项执行阶段 D8-A 时，**优先在纸面和 Python 中核对 $Q_{\text{pooled}}$ 的 $X^1$ 系数直接提取法**，有望将整个 D8-B 压缩至 600 行以内！

---

## 四、专项攻关计划二：六分支树重构（`L-chromatic-trees-six-branching-reconstruction`）

### 4.1 核心现象与五分支旧路线的瓶颈反思

五分支重构之所以用了 59 个文件，是因为它仅使用了一阶截断 `Jet` / `Gleam` 与低维特化通道（`Spin`、`Percolation`、`Grid`），被迫对每种骨架手工消元。而在六分支（6 种拓扑骨架、5 个内部细分间隔 $(i, j, k, l, m)$、6 组悬臂多重集 $(A, B, C, D, E, F)$）中：
- 我们已在 `ChromaticTrees24hFrontierMaster.lean` 中证明三大旧通道在 $n = 24$ 发生**同时全湮灭**；
- 与此同时，本目录的新计算与形式化定理揭示：**零阶自由矩 $\Phi_0 = \operatorname{mom}_\mu(\operatorname{plainShape}_\mu d.\text{tree})$（仅 32 项连通划分交错和）几乎一次性锁定了全部 6 骨架的扇叶度数权重**！在 $4 \le L \le 22$ 全部 `76,738` 组规范权重上，`fiveStar`、`fourFork`、`doubleFork`、`symFork` 四类骨架的同骨架碰撞数为 **`0`**！

### 4.2 两阶段形式化分解与模块蓝图

#### 阶段 SB-A：零阶自由矩 $\Phi_0$ + 一阶 `[t¹]` 锁定骨架与六枢纽扇叶多重集
- **新增模块建议**：`SixBranchingPlainShapeLock.lean`、`SixBranchingBareForkResolution.lean`
- **精确数学步骤**：
  1. **提取零阶自由矩不变量 $\Phi_0$**：
     由上游 `LeafSplit.Spray.measure` 结合本目录 `probe_zero_eq_plainShape`，证明 `Six.Pairing G H d e` 蕴含对一切满足 $\mu_0 = 1, \mu_1 = 0$ 的自由矩序列 $\mu : \mathbb{N} \to \mathbb{Z}$，有 $\operatorname{mom}_\mu(\operatorname{plainShape}_\mu d.\text{tree}) = \operatorname{mom}_\mu(\operatorname{plainShape}_\mu e.\text{tree})$。
  2. **按首项单调度序列反演非裸骨架与枢纽基数 `Weights6`**：
     在多项式环 $\mathbb{Q}[X_2, X_3, \dots]$ 上按连通分量割次数（单边割 $X_a X_{L-a}$、双边割 $X_a X_b X_{L-a-b}$、…、五边全割 $\prod_{u=0}^5 X_{w_u}$）分层提取：
     - 五边全割单项式 $\prod_{u: w_u \ge 2} X_{w_u}$（配合总叶数 $L$ 及无裸点时的 $w_u \ge 1$ 条件）直接读出非零扇叶基数多重集；
     - 单边割项 $-\sum_{e \in E(S)} X_{L_1(e)} X_{L_2(e)}$ 直接恢复 Steiner 骨架的 `minLeafSplits`，结合二边割项唯一区分 `ResidualFiveSkeletonFrontier` 中的 5 类骨架（除裸分叉退化参数族外）。
  3. **一阶 `[t¹]` 专门消解裸分叉跨骨架族与 `longFork / path6` 参数对**：
     对 $\Phi_0$ 仅剩的裸分叉跨骨架合冲族（如 `longFork` $(a,b,a,0,b,a+b)$ 与 `symFork` 对偶族）及 `path6` 极少数参数对，直接套用本目录 `Jet1` 一阶展开模板（同 `syzygyCrossSkeleton24_t0_cancel_and_t1_sep` 与 `syzygyUltimatePath6_24_t0_cancel_and_t1_sep`），通过显式因子 $\mu_3(\mu_2^2\mu_3 - \mu_2\mu_5 + \mu_3\mu_4)$ 等非零自由矩多项式消解碰撞，并结合 `Spin.pins`（悬臂长度幂级数提取）锁定 $(A, B, C, D, E, F)$ 的完整悬臂长度多重集。

#### 阶段 SB-B：高阶 `Jet4` Hankel 筛选 + `Patch.drop6` 锁定 5 个内部细分间隔 `(i, j, k, l, m)`
- **新增模块建议**：`SixBranchingGapCoilInversion.lean`、`SixBranchingComplete.lean`
- **精确数学步骤**：
  1. **已知 $(A, B, C, D, E, F)$ 与骨架类型下的 `coil` 间隔多项式参数化**：
     当 6 个枢纽扇叶固定后，`coil μ t P k` 关于间隔 $k \in \mathbb{N}$ 的作用在截断 `Jet-m` 环中表现为幂零线性算子 $(I + t \mathcal{L}_\mu)^k$（在 `Jet4` 中对任意 $k \in \mathbb{N}$ 精确截断为关于 $k$ 的 $\le 4$ 次多项式 $\sum_{r=0}^4 \binom{k}{r} t^r \mathcal{L}_\mu^r$！）。
  2. **极其重要的代数捷径——`coil` 在 `Jet4` 中关于间隔 $k$ 是精确 4 次多项式**：
     验证并形式化以下关键引理（将无穷个整数间隔 $(i, j, k, l, m) \in \mathbb{N}^5$ 化为 5 变量 4 次代数方程组！）：
     - 对任意中心化多项式 $q = \operatorname{center}_\mu(p)$（满足 $\operatorname{mom}_\mu(q) = 0$），一步转移算子 $\mathcal{T}(q) = \operatorname{center}_\mu((1 + tX) q) = q + t \cdot \operatorname{center}_\mu(X q)$ 满足 $\mathcal{T} - \operatorname{id} = t \mathcal{D}_\mu$，其中 $\mathcal{D}_\mu(q) := \operatorname{center}_\mu(X q)$！
     - 因此对**任意 $k \in \mathbb{N}$**，有精确算子二项式展开：
       $$\operatorname{coil}_\mu(t, q, k) = (\operatorname{id} + t \mathcal{D}_\mu)^k(q) = \sum_{r = 0}^{\infty} \binom{k}{r} t^r \mathcal{D}_\mu^r(q)!!$$
     - 这立刻解释了为何 `syzygyHankelPath6_24`（$(i,j,k,l,m) = (2,0,1,2,1)$ vs $(2,1,2,0,1)$，注意两侧间隔和 $0+1+2 = 1+2+0 = 3$、平方和 $0^2+1^2+2^2 = 1^2+2^2+0^2 = 5$ 全相等，仅三次循环非对称项在交叉乘积中现身！）恰在 **`[t⁴]`** 给出 $-3\det H_4(\mu)$！
  3. **5 变量 Newton/Vandermonde + 最小间隔 `Patch.drop6` 剥离**：
     用算子二项式公式直接写出 `[t¹], [t²], [t³], [t⁴]` 关于 $(i, j, k, l, m)$ 的对称/循环多项式方程组（其系数为通用 Hankel 子式，在自由矩环中非零），辅以 `Patch.drop6` 连通核子树最小度项逐条剥离最短间隔 $\min(i, j, k, l, m)$，即可在不依赖枚举分支的情况下唯一反演 $(i, j, k, l, m)$，彻底闭合 `L-chromatic-trees-six-branching-reconstruction`！

---

## 五、专项攻关计划三：一般 Stanley 树同构猜想（`L-chromatic-trees-stanley-tree-isomorphism-conjecture`）

### 5.1 精确母命题归约：冠树重构 `ProperCore 6 10 32`

在上游已验收模块 `PostDiamSevenAndMinimalDescentAssembly.lean` 中，一般有限树 Stanley 猜想已被严格归约为 `ProperCore 6 10 32`（每个核心顶点至少挂一片叶子的全叶树），并进一步等价于**冠树（Corona Tree）重构命题 `Parent`**：
- 给定两棵核心树 $G, H$（阶数 $r \ge 10$，分支点数 $\ge 6$），构造其冠树 $P(G) = G \circ K_1$ 与 $P(H) = H \circ K_1$（即在 $G$ 的**每一个顶点**上恰连接一片新一度叶，总阶数 $2r$）；
- 证明：若 $\operatorname{CSFEq}(P(G), P(H))$，则 $G \simeq_g H$。

### 5.2 冠树 `Spray` 边覆盖提取与累积量-Hankel 滤过计划

在冠树 $P(G) = G \circ K_1$ 上施加任意阶 `Spray` 算子时，每个核心顶点 $u \in V(G)$ 原本携带因子 $V(t) = 1 + tX$，连上一片新叶（贡献 `coil μ t X 0 = X` 的保留减切断因子 $X - \mu_1 = X$）后，每个核心顶点的有效局部生成元整齐划一地化为：
$$W(t) = V(t) \cdot X = X + t X^2.$$

由此引出三条递进攻关路线：

#### 阶段 ST-A：冠树零阶 `[t⁰]` 边覆盖核心子森林母函数与度序列/子树矩恢复
- **数学机制**：在 $t = 0$ 时，$W(0) = X$，而 $\mu_1 = 0$！这意味着在冠树 $P(G)$ 的零阶 `Spray` 展开中，**核心树 $G$ 的任何孤立顶点分量（大小 $1$）因权重 $\mu_1 = 0$ 而自动湮灭**！
- 从而 $\operatorname{mom}_\mu(\operatorname{probe}_\mu(0, P(G)))$ 精确给出核心树 $G$ 的全部**无孤立点生成子森林（即边覆盖子森林，每个连通分量阶数 $\ge 2$）**的交错自由矩生成函数：
  $$\mathcal{E}_G(\mu) = \sum_{F \subseteq E(G),\; \forall C \in \pi_0(F),\, |C| \ge 2} (-1)^{|E(G)| - |F|} \prod_{C \in \pi_0(F)} \mu_{|C|}.$$
- **首轮形式化目标**（建议模块 `CoronaEdgeCoverMoments.lean`）：
  1. 在纯 `Mathlib` 中对一般有限有根树归纳形式化冠树零阶边覆盖公式；
  2. 提取 $\mathcal{E}_G(\mu)$ 的最低重分量项与最高割项：从单连通项 $\mu_r$、双连通边覆盖割项 $-\sum_{e: |T_1|, |T_2| \ge 2} \mu_{|T_1|}\mu_{|T_2|}$ 直接无条件恢复核心树 $G$ 的**全部非叶桥割大小多重集**（即删去所有核心叶边后的内部边子树大小分布）！

#### 阶段 ST-B：冠树高阶 $W(t) = X + tX^2$ 连通累积量（Cumulant）相消与局部簇重构
- **数学机制**：当 $t \neq 0$ 时，允许核心孤立点以权重 $t \mu_2$ 存活，同时将连通分量 $C$ 的每个顶点赋予二项式插入 $(X + tX^2)^{|C|} = \sum_{j=0}^{|C|} \binom{|C|}{j} t^j X^{|C|+j}$。
- 对多点重标后的生成函数取形式对数（连通累积量变换，Connected Cumulant / Mayer Cluster Expansion），不连通子树的乘积背景恒等相消，第 $m$ 阶累积量仅依赖于核心树 $G$ 中直径受限的连通诱导子树族计数（与 Kelly–Harary 树重构引理中的连通子树牌组直接对接！）。
- **核心攻关命题**（建议模块 `CoronaCumulantSubtreeDeck.lean`）：
  - 证明能否由自由矩环 $\mathbb{Q}[\mu_2, \mu_3, \dots][[t]]$ 中全部阶数的冠树 `Spray` 矩线性张成核心树 $G$ 的**全体连通真子树阶数重数向量**或**删叶连通边界牌组**；
  - 若某类对称核心树对在 $r$ 阶以内落入 $(r+1)\times(r+1)$ Hankel 行列式核，利用本目录建立的 $m$-Jet 算子二项式展开 $\operatorname{coil}_\mu(t, q, k) = \sum_{r \ge 0} \binom{k}{r} t^r \mathcal{D}_\mu^r(q)$ 判定有限阶 Hankel 秩滤过在 $|V(G)| = r$ 时是否达到满秩终止（因为阶为 $r$ 的核心树至多涉及 $\mu_2, \dots, \mu_{2r}$，有限维多项式环是 Noether 环！）。

#### 阶段 ST-C：高阶子立方树（$r \ge 12, \Delta(G) \le 3$）双向对抗搜索校验
- 在推进 ST-A / ST-B 一般性正面证明的同时，利用快速整数/有限域 `Jet-k` 自由矩散列算法对核心阶 $10 \le r \le 16$（对应冠树阶 $20 \le n \le 32$，`ProperCore 6 10 32` 起始窗口！）的全部不可约核心树扫描 `[t⁰..t⁴]` 自由矩碰撞：
  - 若在 $10 \le r \le 16$ 上 `[t⁰..t⁴]` 自由矩零碰撞，则正面证明聚焦于证明 $k \le r$ 阶 `Jet` 自由矩恢复核心桥割牌组；
  - 若发现某对高阶核心树出现高阶 `[t⁰..tᵏ]` 相消，立即提取其精确 Hankel 行列式差值作为新定理收入星汉计划附录，指导最小充分阶数 $k(r)$ 的精确上界。

---

## 六、分阶段执行清单与验证门禁（可直接接续执行）

后续每次会话接续执行时，按以下顺序逐项推进并打勾核验：

- [ ] **Step 1（最快见效 · 直径 8 突破口核验）**：编写 Python 原型脚本核验单中心合并多项式 $Q_{\text{pooled}}(X, y; M) = \prod_{s \in M}(X\operatorname{forest}_2(s)+C(y)) + C(y)\sum_{s \in M}\operatorname{forest}_2(s)$ 的 $X^1$ 系数提取法与三态留数分配在 $19 \le n \le 23$ 全部 `3,125,752` 棵 $|V_{\text{core}}| \ge 9$ 直径 8 树上是否 100% 代数闭合，随后在锁定环境中形式化 `DiameterEightSingleCenterPole.lean` 与 `DiameterEightBranchAllocation.lean`。
- [ ] **Step 2（六分支核心捷径形式化）**：在纯 `Mathlib` 中形式化**算子二项式恒等式** $\operatorname{coil}_\mu(t, \operatorname{center}_\mu p, k) = \sum_{r=0}^m \binom{k}{r} t^r \mathcal{D}_\mu^r(\operatorname{center}_\mu p) \pmod{t^{m+1}}$，将六分支树 5 个细分间隔 $(i, j, k, l, m)$ 的任意阶恢复化为固定次数代数方程组反演，完成 `SixBranchingPlainShapeLock.lean` 与 `SixBranchingGapCoilInversion.lean`。
- [ ] **Step 3（冠树 `ProperCore 6 10 32` 边覆盖与 `Jet-4` 窗口扫描）**：对 $10 \le r \le 16$ 核心树构造冠树 $G \circ K_1$，运行自由矩 `[t⁰..t⁴]` 流式碰撞扫描，并在纯 `Mathlib` 中形式化 `CoronaEdgeCoverMoments.lean`。
- [ ] **Step 4（锁定环境预检与开源发布双门禁）**：
  1. 任何拟提交远端研究台（`--problem chromatic-trees`）的完整原题证明，必须先在锁定 `leanprover/lean4:v4.36.0` 环境下通过 `-DautoImplicit=false -DrelaxedAutoImplicit=false` 零警告编译、`#print axioms` 仅含 `[propext, Classical.choice, Quot.sound]` 且 `goldbach-cli submit --dry-run` 预检通过后，方可按授权私密上传并等待远端回执；
  2. 每一阶段产出的独立纯 `Mathlib` 结构定理与标准库复算程序，均同步合入星汉计划 `reductions/2026/`，运行 `python -B -X utf8 reductions/2026/check.py` 与 `python -B -X utf8 verify.py` 双门禁通过后更新 `SHA256SUMS.txt` 公开推送（严禁混入未验收题面模板或私密回执）。
