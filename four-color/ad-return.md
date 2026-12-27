# 两个接点之间的路，可以靠重走抹掉符号吗？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [主文](two-halvings.md) · [十二项](twelve-defect.md) · [AD 分隔](ad-wall.md) · [内表与四相回返](inner-turn.md) · [Lean 入口](Lean/Study.lean)

> 同一个顶点可以在一条路上出现好几次。只要还在同一份实现里，它的颜色、前驱和可达区域就得一并复用。哪些差额会在重走时消失？

[上篇](inner-turn.md)找到了两个接点。它们在两种颜色分组中分别连通，在交集里却无法接通。这次沿离开交集的路径走下去，得到了两项限制。

1. **若控制位属于 AD，它必须在 $r$ 侧，十步后控制位本身保持原向。** 上篇找到的分隔位仍然翻向。两次读数不同的 AD 分支已排除。见 [`fixed_return`](Lean/ThirteenPathReturn.lean#L58)、[`must_inside`](Lean/ThirteenPathReturn.lean#L70)。
2. **每个小块各有一个逐行翻向的自由 BC 分量，连接两个接点的路必须完成一次或奇数次有向环绕。** 精确说，存在下文所定义的有支撑的路，每一条这样的路在五道切口上都有同一个奇数净量。见 [`AdLine.next_flip`](Lean/ThirteenPathNext.lean#L51)、[`route`](Lean/ThirteenPathResult.lean#L56)、[`forcedCrossing`](Lean/ThirteenPathResult.lean#L42)。

这里追踪的是一条**开路**在五个等级上的整数净量。它与[十二项对边问题](exact-slots.md)中的分量净量、[分隔圈](ad-wall.md)上的闭路净量各有自己的定义。三者没有相加。

## 一　两头能接通，怎样保留相邻面信息

沿用五圈、有限支撑、固定边界与支撑外取色，删去中心后使用反设“没有双重复用”。保留有向三角面表和闭走可由三角形生成的条件。三块时取大块 $P$，控制位 $j$ 属 AD。对任一小块 $Q$，已知整批运行

$$
P_{\iota\eta}\longrightarrow Q_\eta\longrightarrow P_{\kappa\eta},
\qquad (\iota\eta)_j=p_0,\quad(\kappa\eta)_j=q_0 .
$$

一箭头表示换色五步后对齐。两端分别填满指定的半块。$p_0=q_0$ 等价于 $j$ 在 $r$ 侧，这里的侧别由只经 AD 点及自由 BC 点能否到达 $r$ 决定。设 $k$ 是隔开 $j$ 与五圈的自由 BC 分量。两处内表过渡的第三点 $d,w$ 在 $P$ 的 AD 中相通，在 $Q$ 的同一个外侧自由 BC 分量 $m$ 中也相通。对每个固定的 $\eta$，下面两个命题恰有一个成立。

$$
B_\eta(z) := \big[P_{\iota\eta}(z)=A\ \Longleftrightarrow\ Q_\eta(z)=C\big],\qquad z=d,w .
$$

把 $P$ 的 AD 点集记作 $U$，$Q$ 上的 $m$ 点集记作 $T$。沿 $T$ 的一步称为有支撑，当且仅当它是实际边，且满足以下任一项。

- 两个端点都在 $U$ 内。
- 存在第三个顶点与这一边组成三角形。

**不预设任意边都在面表上。** 设一个真假判断沿 $T$ 中所有有支撑的步都不变，取其指示数 $v$。在两端都属 $T$ 的边上放 $v(b)-v(a)$，其余边记零。所有三角形边上的数都为零，因而整张图上有整数势。沿 $U$ 路看，势差为零。沿原 $T$ 路看，势差为 $v(w)-v(d)$。所以两端判断相同。取判断为“能从 $d$ 沿有支撑的 $T$ 路到达”，就得到一条这样的路。证明只用共用端点和实际边，不限制两条路如何相交。见 [`SupportedStep`](Lean/ThirteenPathTransfer.lean#L14)、[`TriangleSpan.transfer`](Lean/ThirteenPathTransfer.lean#L26)、[`TriangleSpan.supported`](Lean/ThirteenPathTransfer.lean#L64)。

## 二　一条交界边对整批运行提出什么要求

考虑 $T$ 里的边 $a b$，在 $P$ 中 $a$ 属 BC。这一步若有支撑，就存在同一个第三点。把这一三角形在出发、中间、返回三列中逐项对齐。见 [`crossing`](Lean/ThirteenPathPair.lean#L64)、[`Crossing.from_B`](Lean/ThirteenPathSignal.lean#L36)、[`Crossing.from_C`](Lean/ThirteenPathSignal.lean#L43)。

| 当行中间列的 $a$ | 同一行里再有以下读数 | 两端列的 $a$ 都被迫读 |
|---|---|---|
| B | 出发列的 $b$ 为 A 或属 BC | C |
| C | 返回列的 $b$ 在前一帧为 A 或在返回列属 BC | B |

可否挑另一行让这两个结论落空？这里有一处关键的量词。两行中间位 $m$ 相同当且仅当它们在出发列的 $k$ 相同，返回列也如此。每行这两个 $k$ 读数相反。见 [`AdLine`](Lean/ThirteenPathLine.lean#L40)。

- 若 $a$ 在 $k$ 上，两端读同一个颜色立刻矛盾。
- 若 $a$ 不在 $k$ 上，先选择中间位的读数，再在实有的半块里指定 $a$ 的一种可取色。若 $b$ 属 AD，仍能保持原先指定的 $b$ 读数，因为变更的是 BC 位。若 $b$ 属 BC，表内只要求它的分组。见 [`AdLine.recover`](Lean/ThirteenPathLine.lean#L100)。

于是只要 $P$ 中 $a$ **可以**读 B，$b$ 在每份出发行里都读 D。只要 $a$ **可以**读 C，$b$ 在每份返回行的前一帧都读 C。见 [`AdLine.force_D`](Lean/ThirteenPathForce.lean#L57)、[`AdLine.force_prev`](Lean/ThirteenPathForce.lean#L76)。特别地，$a$ 若为自由 BC 点，$b$ 只能是内表所用的 AD 类型。见 [`AdLine.mobile_inside`](Lean/ThirteenPathDirection.lean#L83)。

## 三　排除 $p_0\ne q_0$

此时两处第三点都在 $j$ 上。对选定的 $\eta$，把 $j$ 上的判断 $B_\eta$ 延伸到外侧自由 BC 点，那里改读 $Q_\eta(a)=C$，其余点判假。见 [`badge`](Lean/ThirteenPathBadge.lean#L43)、[`outer_j`](Lean/ThirteenPathSide.lean#L62)。

从 $j$ 出发，沿 AD 边仍在 $j$ 上。若相邻点属 BC，它必须自由。否则它能沿本组接到五圈，从 $j$ 经过这个点到五圈的路就避开了分隔位 $k$。见 [`next_mobile`](Lean/ThirteenPathNear.lean#L61)。两点又在 $r$ 的同一侧。反向从这样的外侧自由 BC 点出发，由上节的逐边约束，邻点在内表类型里，且和它同侧，于是只能回到 $j$。

在这种进出步上，AD 点出发时读 D，小块中的两个 BC 色沿边相反，延伸后的判断恰好保持。AD 内步保持原判断。由第一节的势差论证，两端读数相同，与 $B_\eta(d)$ 和 $B_\eta(w)$ 相反矛盾。见 [`AdLine.at_exit`](Lean/ThirteenPathBadge.lean#L54)、[`AdLine.badge_step`](Lean/ThirteenPathBadge.lean#L65)、[`AdLine.outside_same`](Lean/ThirteenPathReturn.lean#L43)。

## 四　控制位同向时，开路为什么有奇数净量

现在 $p_0=q_0$。对每个 $\eta$，存在实际行 $\rho$ 使 $\kappa\eta=\iota\rho$，再走五步就回到 $Q_\rho$。因为 $k$ 翻向，$\rho_m\ne\eta_m$。由此同一批记录可以继续读成 $P,Q,P,Q$。见 [`further`](Lean/ThirteenPathNext.lean#L43)、[`AdLine.next_flip`](Lean/ThirteenPathNext.lean#L51)。两个小块分别用自己的 $m$。

两处第三点现在都在 $P$ 的 $r$ 侧固定 AD 分量中。沿有支撑的 $T$ 路，从 $P$ 的 BC 点走向下一点，下一点必为固定 AD。若属根区，只能读 D。若属另一侧，只有固定 B 接固定 D 或固定 C 接固定 A 两种可能。见 [`inner_pin`](Lean/ThirteenPathSide.lean#L66)、[`AdLine.enter`](Lean/ThirteenPathNext.lean#L63)、[`AdLine.via_D`](Lean/ThirteenPathEntry.lean#L61)、[`AdLine.via_outer`](Lean/ThirteenPathEntry.lean#L72)。

给每个点两份读数 $F,M$。本节的 $F$ 只表示整数等级。

| 在 $P$ 的身份 | 等级 $F$ | $M$ 取 1 的条件 |
|---|---:|---|
| 外侧固定 A | 0 | $Q_\eta=C$ |
| 外侧固定 D | 1 | $Q_\eta=C$ |
| 固定 B 或自由 BC | 2 | $Q_\eta=C$ |
| 其他 AD | 3 | $\neg B_\eta$ |
| 固定 C | 4 | $Q_\eta=C$ |

由 [`rung`](Lean/ThirteenPathRung.lean#L43)、[`signAt`](Lean/ThirteenPathRung.lean#L66)、[`AdLine.move`](Lean/ThirteenPathMove.lean#L91)，沿路每一步或两项都不变，或等级在模五圈上走一格且 $M$ 对调。特别是 $F(d)=F(w)=3$，$M(d)\ne M(w)$。设 $C_i(a,b)$ 为从 $i$ 到 $i+1\bmod 5$ 记 $+1$，反向记 $-1$，其余记零。记

$$
s(a,b)=5C_4(a,b)+F(b)-F(a),\qquad
h_i(a)=(F(a)-i-1)\bmod 5.
$$

每步有 $|s|\le1$，$s\equiv M(b)-M(a)\pmod2$，还有整数等式

$$
5C_i(a,b)=s(a,b)+h_i(a)-h_i(b).
$$

沿开路相加，首尾等级相同使最后两项抵消。因首尾符号相反，$\sum s$ 为奇数。故存在**同一个奇数** $n$，使

$$
\sum C_0=\sum C_1=\sum C_2=\sum C_3=\sum C_4=n,\qquad
\sum s=5n,\qquad \text{路的边出现数}\ge5|n|.
$$

见 [`FiveWalk.cut`](Lean/ThirteenPathCuts.lean#L40)、[`FiveWalk.odd`](Lean/ThirteenPathCuts.lean#L60)、[`AdLine.odd_cuts`](Lean/ThirteenPathOdd.lean#L55)。这里没有假定 $n$ 为正，也没有限制折返次数。取切口 0、1、4，能在同一条路上找到外侧固定 A 与 D、固定 D 与 B、固定 C 与 A 三种实边。切口 1 还排除了等级 2 的点是自由 BC 的可能。见 [`AdLine.rung_B`](Lean/ThirteenPathHit.lean#L91)、[`AdLine.passages`](Lean/ThirteenPathOdd.lean#L69)。

## 五　走到哪一步了

[`three_paths`](Lean/ThirteenPathResult.lean#L87) 在加上邻点沿面连通后把上述分支与 BC 控制位的[十四次接触面下界](fan-contradiction.md)合并。AD 的逐批结论本身无需这个附加条件。本篇只排除了控制位十步后改变的 AD 情形。后续的[十五步出口](fifteen.md)证明保持同向时连续交替的四列不相容，见 [`impossible`](Lean/ThirteenSignalApply.lean#L66)。在上述有向三角面及三角形生成条件下，AD 控制分支由此排除。BC 控制位及更多分组仍待处理。

证明对单个三角形作有限颜色的逻辑推理，再用路径归纳、势差和整数恒等式。没有用地图分类表或外部计算结果作证明前提。可由 [Study.lean](Lean/Study.lean) 复核。
