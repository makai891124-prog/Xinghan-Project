# 每一张面都有一份负的互补贡献

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [把两侧放在一起](paired-terms.md) · [中间层](middle-mass.md) · [互动](paired-rim.html) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

顺着[四位上界](rim-space.md)有一个值得尝试的想法。对一对互补面表，偶数一侧能否总有不少于奇数一侧的单点簇？如果能，就可以逐对保证非负，空表一对再给出一个严格正数。

在原来的归约场景里，只选任意一张面 $F$ 就能看出这个想法会失败。设余下的面为 $U$。有

$$
h_{\{F\}}\ge3,\qquad h_U=0,\qquad b_U-b_{\{F\}}<0 .
$$

这是 [`three`](Lean/FourteenOneTriangleBudget.lean#L122)、[`zero`](Lean/FourteenOneTriangleOpposite.lean#L99)、[`negative`](Lean/FourteenOneTriangleResult.lean#L124) 的内容。不用挑一张特制的地图。

## 一　五处中哪些能同簇

只选一张面，三点必同值，面外任一顶点都能独自点亮。故任意两个不同的顶点被锁在一起，恰好表示它们都在这张面上。见 [`isolate`](Lean/FourteenOneTriangleEdge.lean#L98)、[`link_iff`](Lean/FourteenOneTriangleEdge.lean#L110)。

在归约场景里，[五环没有弦](last-face.md)，故一对隔位的边界点必能在单选核中分开。对补面表来说，只要有一个位置能独取一位，按[相邻两处的约束](paired-terms.md)，那两个隔位的点在单选核中就必须永远相同。矛盾。五处全部如此，所以补表没有任何四比一。

## 二　单选项恰好有多重

记 $r_F$ 为面 $F$ 所含外环边的条数。沿五环看，位置要么单独成簇，要么和左邻绑定，要么和右邻绑定。后两种不能并存，故 $h+2r_F=5$。同时每对隔位点中至少一个单独成簇，由此 $h\ge3$。见 [`per_seat`](Lean/FourteenOneTriangleOpposite.lean#L129)、[`two_seats`](Lean/FourteenOneTriangleBudget.lean#L104)、[`budget`](Lean/FourteenOneTriangleBudget.lean#L134)、[`states`](Lean/FourteenOneTriangleResult.lean#L114)。

用 $c_0$ 数五处全同、其他顶点任意的所有报告。空选核重 $16c_0$，单选核重总是它的四分之一。把 $t=r_F$ 和 $k=4c_0$ 代入 $(2+t)k=4(h+3)c$，得到

| $r_F$ | $h$ | $c$ | $b$ |
|---|---|---|---|
| 零 | 五 | $c_0/4$ | $5c_0/4$ |
| 一 | 三 | $c_0/2$ | $6c_0/4$ |

合写为 $4b_{\{F\}}=(5+r_F)c_0$，见 [`raw`](Lean/FourteenFirstMassBill.lean#L105)、[`fixed`](Lean/FourteenFirstMassBill.lean#L113)。这些分数只用来展示比例，Lean 全程在整数里乘回分母。

## 三　全部单选项合计

外环每条边在全表中恰好出现一次，故 $\sum_F r_F=5$，见 [`reading`](Lean/FourteenFirstMassHits.lean#L120)、[`sum`](Lean/FourteenFirstMassHits.lean#L127)。设总面数为 $m$。全部单选项的绝对值之和乘四，恰为 $(5m+5)c_0$，见 [`bill_sum`](Lean/FourteenFirstMassResult.lean#L118)。

这和空表的正数、全选表的零、只缺一张面时的零，一起给出[首尾四层的精确差额](middle-mass.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
