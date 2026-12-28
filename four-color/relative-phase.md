# 五位如何反过来限制图上的真实边

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [五位表](five-phases.md) · [路径判据](free-port.md) · [整组计数](phase-mass.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

在[五位表](five-phases.md)的假设下，取一份实际实现，假定整盘无出口。五个外沿第三点会把一份可检查的邻接限制带回原图。

## 一　拓扑位置不预先指定

每个 $Z_i$ 都在五圈之外，五个 $Z_i$ 两两不同。并且

$$
Z_i\sim Y_j\quad\Longleftrightarrow\quad j=i\ \text{或}\ j=i+1\pmod5 .
$$

先看不会重合的原因。五位反转前后，外圈完全不变，每个第三点却都真的换了颜色。如果第三点就在外圈，这两件事无法同时发生，见 [`apart`](Lean/FourteenRimShellPins.lean#L56)。

再选合适的起点，把正在考察的边放到第 3 席。此处 $Y_3,Y_4$ 的颜色为 $01,10$，其余三个外圈点只用 $00,11$。两份相反的实现让 $Z_3$ 分别取遍 $00,11$，所以不能再有第三条连向外圈的边。起读位置每次前进两席，五次会遍历全部位置。由此得到 [`single`](Lean/FourteenRimShellPins.lean#L63)、[`ports`](Lean/FourteenRimShellDistinct.lean#L71)。两条不同边的端点集合不同，第三点也必须不同，见 [`distinct`](Lean/FourteenRimShellDistinct.lean#L79)。

## 二　相对方向由接触方式决定

| 真有的边 | 无出口时每一份实现都必须满足 |
|---|---|
| $Z_i\sim Z_{i+1}$ | $\rho_i=\rho_{i+1}$ |
| $Z_i\sim Z_{i+2}$ | $\rho_i\ne\rho_{i+2}$ |

以 $Z_0,Z_1$ 为例。若它们的方向相反，按五位表两端会取相同的颜色。另一些位置需要把全反的一份也拿来检验。以 $Z_0,Z_2$ 为例，方向同取 1 时都读到 $10$，同取 0 时在全反的一份中都读到 $10$。必要时挪动起点，在新起点同样检查。证明见 [`neighbor`](Lean/FourteenPhaseStepsSigns.lean#L69)、[`skip`](Lean/FourteenPhaseStepsGraph.lean#L51)。

沿着这些边走，每经过一条隔席边就翻一次方向。回到同一点时，隔席边的条数必为偶数。例如三条边 $Z_0 Z_1,Z_1 Z_2,Z_2 Z_0$ 无法同时存在。这里是沿路相乘的直接推论。

## 三　相对方向怎样锁住时间交接

任意两份可实现读数逐位比较。若两个第三点之间有边，在一个端点读数是否变化，与在另一个端点是否变化完全等价，见 [`phase_again`](Lean/FourteenPhaseStepsGraph.lean#L70)。如果 $Z_4$ 和其他任一第三点相邻，它就不能单独翻动。于是每一种合法交接都按预定规律走，且 $Z_4$ 必须在 $q=1$ 中接回外圈，见 [`synchronized`](Lean/FourteenPhaseStepsResult.lean#L39)、[`touches`](Lean/FourteenPhaseStepsResult.lean#L57)。

并未假设五个第三点之间有任何一条边。若这五点互不相邻，后两节的边条件不提供额外的连接保证，仍可用[联合计数](phase-mass.md)和[带符号统计](root-signal.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
