# 让负闭路沿真正的时间轴走一遍

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [对半事件](equal-events.md) · [所有切口](every-cut.md) · [长度下界](cycle-length.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

十层计数把时刻按十取余。在这张表上回到同一格，可以是真正回到原时刻，也可以是走到了十步、二十步以后。怎样区分这两件事？

定时间边的增量为沿实际交接顺序走记 $+1$，逆向记 $-1$，同层边记 0。因[层号沿旧十时刻顺序排列](ten-grids.md)，这里实际交接由第 $i+1$ 层走到第 $i$ 层。整条路的增量和记作 $L$。

**对任意非空的五位组，在无出口假设下，每条简单负闭路都满足 $L=10k$，其中 $k$ 是非零整数。** 见 [`multiple`](Lean/FourteenTimeTraceResult.lean#L79)。这里的圈数可以为负，换个方向走即可改变符号。

## 一　一份实现必须给整条路作证

固定[五位读数](five-phases.md)的一个真实起点。每次按已给的交接规则得到下一份，产生一条真实记录序列。序列不必十步复原。见 [`run`](Lean/FourteenSharedTruthTrail.lean#L82)、[`exists_run`](Lean/FourteenSharedTruthTrail.lean#L100)。

在同一层，同一图上的一对互斥半数事件，总和恰好用尽全部实现，所以在任取的一份实现中都互为补集。计数到逐份的步骤见 [`misses`](Lean/FourteenSharedTruthCount.lean#L59)、[`one`](Lean/FourteenSharedTruthCount.lean#L76)、[`horizontal`](Lean/FourteenSharedTruthLinks.lean#L59)。沿序列的相邻两份，传递边两端的事件真值相同，见 [`vertical`](Lean/FourteenSharedTruthLinks.lean#L71)。

把一条有限路放在这条序列上。任选足够靠后且层号对齐的起始时刻 $n$，例如要求 $n$ 不小于路长，便不会因中途退步越过起点。沿路逐条加增量，遇到相同物理点和相同实际时刻，重复读取同一份记录。设路径起、终事件为 $u,w$，同层互斥边的数量为 $H$，则

$$
[\,w\text{ 在 }n+L\text{ 成立}\,]\equiv
[\,u\text{ 在 }n\text{ 成立}\,]+H\pmod2 .
$$

见 [`atEnd`](Lean/FourteenTimeTraceLag.lean#L90)、[`step`](Lean/FourteenTimeTraceFollow.lean#L65)、[`follow`](Lean/FourteenTimeTraceFollow.lean#L84)。退一步沿刚才同一列记录读取，不需要倒着猜另一份内部着色。

## 二　时差为何不能为零

闭路回到同一事件，所以终点层号和起点相同，$10$ 整除 $L$。若 $H$ 为奇数，终点事件在 $n+L$ 时的真假恰好和 $n$ 时相反。此时 $L=0$ 会让同一份实现里的同一个事件同时为真和假。见 [`offset`](Lean/FourteenTimeTraceResult.lean#L62)、[`complement`](Lean/FourteenTimeTraceResult.lean#L68)。

这个结论比“某个时刻会翻动一次”更具体。对这条闭路，任意一条按该规则展开的真实轨道、任何足够晚并与它对齐的起点，都必须在同一个净时差上翻转该事件。至于这个翻转能否继续下去，[单点例子](one-point-loop.md)说明这件事本身并不矛盾。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
