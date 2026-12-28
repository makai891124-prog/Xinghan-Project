# 围住未接回的分量，保留相消后剩下的边

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [互补森林](complement-forest.md) · [最小面表](minimal-surface.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

继续用同一个五边界面表。把所有留在 $P$ 中却走不到外圈的顶点放入集合 $U$。取出所有与 $U$ 相交的三角面，各自按原来的方向写出三条边。得到一张有重数的边表 $D$。每个三角面单独就是闭流，因此总和也闭。

## 一　为什么不会漏出经过 $P$ 的边

先看 $u\in U$。它不是外圈点。所有经过它的面都被选中，所以每一条与它相接的边在两侧各出现一次，净量零。

再看 $u\in P$ 且能接回外圈。经过它的面一张也没有选中。否则某个 $U$ 中的顶点与它同属一张三角面，二者相邻，走一步就能接上它的回程，和 $U$ 的定义矛盾。

所以 $D$ 的非零净量只能出现在 $Q$ 边上。见 [`no_side`](Lean/FourteenDualRegionFace.lean#L67)、[`silent`](Lean/FourteenDualRegionFlow.lean#L50)、[`circulates`](Lean/FourteenDualRegionFlow.lean#L69)。到这一步没有要求 $P$ 与每张面相交。

## 二　为什么一条边也不剩就意味着一张面也没有选中

若 $U$ 非空，支撑上的每个点都实际出现在面表中，故至少选中了一张面。若所选面的每一条边都正反抵消，就可删去这一批面，保持原来的有向边界，违反面表最小性。见[面表最小性对选面的推论](Lean/ThirteenSupportMinimal.lean)、[`missing`](Lean/FourteenDualRegionResult.lean#L40)。

因此只要有一个未接回的分量，$Q$ 中就有非零闭流。在森林上删去一条边后，可以用任一端可达的集合做割，闭流通过该割的净量为零，而这条边是唯一可能带流的跨割边，故它也只能为零。逐边使用便与非零闭流矛盾。见[森林的割](Lean/ThirteenSupportQuiet.lean)与 [`all`](Lean/FourteenDualRegionResult.lean#L52)。

## 三　前提分别用在哪里

在这个方向，$P$ 与每张面相交的条件可以省去。反方向不能随意省。例如把 $P$ 取为空集，所有 $P$ 点都能接回外圈这一命题空真，而整张三角盘显然包含三角形。这个区别提醒我们，分开两个方向以后，才能看清究竟借用了哪一层结构。

把 $P$ 取为 $AC$，$Q$ 取为 $BD$，再把 $P$ 换成 $AD$，就能把[分组的大小变成两类阻挡路的限制](path-pair.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
