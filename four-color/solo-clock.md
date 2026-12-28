# 什么样的负闭路能完全停在同一个原顶点上

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [对半事件](equal-events.md) · [长度下界](cycle-length.md) · [四周期](four-beats.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

固定同一张图、一个非空的外沿五位组和一个原顶点 $x$。保留[整盘无出口](ten-grids.md)的假设。以下两件事等价。

* 有一条负闭路，全程只使用 $x$ 上的事件。
* 在 $x$ 上，十层相邻两层交替呈现两种计数分布。一种是 A、B 各占一半，另一种是 C、D 各占一半，余下两色为零。

精确证明见 [`iff_alternating`](Lean/FourteenSoloClockResult.lean#L76)。进一步，存在一条恰好十五边的简单负闭路，等价于某个点出现上述交替，见 [`shortest`](Lean/FourteenSoloClockResult.lean#L89)。推导不要求其他点也只有两种可能颜色。

## 一　怎样把闭路的反号读成一道单点计数

固定 $x$，令 $b_i=[2M_i(x,B)=N]$，表示第 $i$ 层是否有一个 B 半数事件。给同一点上的不同事件指定下面的整数 $r$。

| 事件 | $r$ |
|---|---|
| D | 0 |
| B | 1 |
| C | $1+b_i$ |
| A | $[2M_i(x,D)=N]$ |

同层两个互斥半数事件的 $r$ 之差一定是奇数。比如 D、C 各一半时 B 为零，读数分别为 0、1。B、C 各一半时读数为 1、2。若包含 A，它的标定恰与另一个半数相反。见 [`side`](Lean/FourteenSoloClockGate.lean#L89)。

时间传递的边从第 $i-1$ 层走到第 $i$ 层时，$r$ 增加 $b_i$。D 到 B 时必增 1，B 到 C 时由上表直接读出。反过来走变号。见 [`up`](Lean/FourteenSoloClockGate.lean#L78)。

沿路把所有 $r$ 的差相加，首尾为零。用[逐道切口的净穿越](every-cut.md)把时间边按切口合并，每道都穿过 $k$ 次。于是同层互反边数 $H$ 满足

$$
H\equiv k\sum_{i=0}^{9} b_i \pmod 2 .
$$

这一步用到整条路径都在同一个点上，切口权 $b_i$ 才与从哪里穿越无关。见 [`measure_sum`](Lean/FourteenSoloClockMeasure.lean#L73)、[`common`](Lean/FourteenSoloClockMeasure.lean#L86)、[`step`](Lean/FourteenSoloClockParity.lean#L71)、[`odd`](Lean/FourteenSoloClockParity.lean#L102)。因此 $k$ 和 $\sum_i b_i$ 都是奇数。

## 二　十个相邻窗口同时取等

每一道切口都要经过一条时间边。在第 $i+1$ 层的一端要么有 B 半数，要么有 C 半数，后者恰好是第 $i$ 层的 B 半数。所以 $b_i+b_{i+1}\ge1$。

连续三个 $b$ 又不能全为 1。若全为 1，则中间层的 C、B、D 各占一半，已经超过整组总数。十个位置的约束相加得到

$$
2\sum_i b_i\ge10,\qquad 3\sum_i b_i\le20.
$$

夹在其中的奇数只有 5。第一项取等，便要求所有相邻两项之和都恰好为 1。见 [`cover`](Lean/FourteenSoloClockCover.lean#L95)、[`cap`](Lean/FourteenSoloClockCover.lean#L105)、[`exact`](Lean/FourteenSoloClockFive.lean#L84)。

当 $b_i=0$，前后两项都为 1，传来的 C 和 D 恰好各半。再用同一条传递关系，夹在两个 CD 层之间的 B 半数层只能是 AB 各半。详见 [`onlyCD`](Lean/FourteenSoloClockPattern.lean#L87)、[`onlyAB`](Lean/FourteenSoloClockPattern.lean#L102)、[`solo`](Lean/FourteenSoloClockTrip.lean#L71)。

## 三　从交替反向造出十五条事件边

在任意 CD 层 $i$，连续走

$$
D_i\longrightarrow C_i\longrightarrow B_{i-1}\longrightarrow D_{i-2}.
$$

第一条同层边翻向，后两条沿时间传递保持方向。每组三步推进两层，五组恰好回到最初的节点。总共十五个互异节点、五次翻向，构成负闭路。见 [`trip`](Lean/FourteenSoloClockTrip.lean#L85)、[`distinct`](Lean/FourteenSoloClockCircle.lean#L82)、[`realize`](Lean/FourteenSoloClockCircle.lean#L100)。这个反向构造只需十层计数条件和该点的交替分布。

[周围的邻点](nearby-splits.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
