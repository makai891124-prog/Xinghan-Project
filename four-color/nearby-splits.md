# 一个点在交替，为什么每个邻点都得分歧

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [对半事件](equal-events.md) · [单点闭路](solo-clock.md) · [十层表](ten-grids.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

从平面上的一点往外看。它的邻点可以很多，也许几乎全都确定。再加一条轴，把同一个物理点在十个时刻的计数并排放好。空间上只知道两点相邻，时间上却能看清一份多数要占用几个位置。

**只要一个点出现单点负闭路，每个邻点都至少有一层没有严格多数。** 而且这一层可选在中心点的五个 $AB$ 层中。各个邻点取得的时刻可以不同。

## 一　同一个位置的三次读数

在[十层表](ten-grids.md)的每一层有 $N>0$ 份实现。记 $M_i(y,D)$ 为第 $i$ 层把 $y$ 涂为 $D$ 的份数。时间下标按模十读，层号递增与真实前进方向相反。表满足

$$
M_i(y,D)=M_{i+1}(y,B)=M_{i+2}(y,C).
$$

若某色占比超过一半，称它在这一格占严格多数。若各色都不超过一半，称这一格有**分歧**。分歧是对同组多份实现的观察。一份实现内，每个点只有一种颜色。

设 $x$ 在 $AB$ 对半和 $CD$ 对半之间逐层交替。把 $x$ 称作交替点，下文也称邻域的中心。它与原五邻点问题中待补的顶点是两个位置。设 $y$ 与 $x$ 相邻。

## 二　五个位置，成双消耗

在 $x$ 的一个 $AB$ 层，$y$ 的 $A,B$ 都不能过半。此处若有严格多数，只能是 $C$ 或 $D$。在 $x$ 的一个 $CD$ 层，$y$ 的 $D$ 也不能过半。这些不等式来自相邻两点取同一色的份数之和至多为 $N$。

因此 $y$ 的每一次 $D$ 多数都落在一个 $AB$ 层，并在下一个 $AB$ 层变成 $C$ 多数。反过来，此处的每一次 $C$ 多数也恰由前一个 $AB$ 层的 $D$ 多数产生。两种多数不能重叠。若 $K$ 是 $y$ 在十层中获得 $D$ 多数的次数，$U$ 是五个 $AB$ 层中 $y$ 有分歧的次数，就得到

$$
U+2K=5.
$$

逐层等式见 [`localCount`](Lean/FourteenNearSplitLocal.lean#L61)，五层计数见 [`five`](Lean/FourteenNearSplitAccount.lean#L59)、[`account`](Lean/FourteenNearSplitAccount.lean#L73)。所以 $K\le 2$，$U$ 只能是 $1,3,5$，见 [`out`](Lean/FourteenNearSplitAccount.lean#L79)、[`miss`](Lean/FourteenNearSplitAccount.lean#L85)。这个论证不需要预先假设分歧格各有几种颜色。

## 三　放回原图

假设没有出口，取一个非空五位组。此时外面五点 $Y_i$ 和五个边界第三点 $Z_i$ 在每层都有确定的颜色。所以**交替点不能与这十点中的任何一点相邻**。见 [`interior`](Lean/FourteenNearSplitResult.lean#L52)、[`blocked`](Lean/FourteenNearSplitResult.lean#L59)。这给出一种纯粹由同一张表算出的空间限制。

接着把 $y$ 的另外五层放回来，会发现[分歧层数存在缺口](tight-times.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
