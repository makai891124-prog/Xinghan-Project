# 三名可见控制点能让六圈改配吗？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [全行二选一](two-options.md) · [最短表的邻点与路径](hidden-paths.md) · [表内外回返](table-core.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

**不能。** 在[六圈论证](six-cycle.md)中加上两批十步回返。固定同一张最短面表。若自由 BC 控制分量 $J$ 在表内至多出现三个不同的点，并且正反抵消后的余边至多六条无向边，或其端点至多六个，那么每一张接触外部 AD 边的面，在所有行和两种分组中都有同一张回应面。

这里沿用外侧 BC、逐行跨组边取等、三角形生成闭走和 [`small_fixed`](Lean/ThirteenSmallControlLocked.lean#L52) 所列的回返条件。三块反设的入口是 [`three_locked`](Lean/ThirteenSmallControlLocked.lean#L76)。计数的是可见点，不限制 $J$ 在表外有多少点。结论固定的是面，未规定每次从面到根都走同一条路。

## 一　为什么不能直接把六和四相加

用 $T$ 记所有接触 $J$ 的面数。每张面恰有一个或两个点属于 $J$。三个点全在 $J$ 会让三角形只用 B、C 两个颜色。按三角形定向作循环换位，恰有一个内点的面记下有向 AD 对边，得到表 $E$。恰有两个内点的面记下有向 BC 内边，得到表 $F$。见 [`star_sum`](Lean/ThirteenSmallControlBudget.lean#L69)。

$$T=|E|+|F|.$$

最短表中任何有向边只用一次，见 [`sides_once`](Lean/ThirteenSmallControlOnce.lean#L72)、[`trace_once`](Lean/ThirteenSmallControlTrace.lean#L45)。三名控制点按 B、C 两色分开后，至多能给两条无向内边，所以 $|F|\le4$，见 [`splitAt.four`](Lean/ThirteenSmallControlFour.lean#L46) 和 [`star_four_extra`](Lean/ThirteenSmallControlBudget.lean#L96)。

假设有一张面发生改配。[前篇](two-options.md)迫使六条有向余边组成一圈。可是六只数**抵消后**的边。$E$ 里可能另有同一物理边的两个相反方向。必须先排除这笔抵消，才能写 $|E|\le6$。

## 二　两对不相邻的控制点，必须是同一对

沿有向六圈依次记 $a,b,c,d,e,f$。按前篇的同步命名，选一行和一种分组，使 $a,c$ 在 $J$ 外相通。这一行的 $a$ 与 $e$ 在两种分组中都有表内的纯内路径，于是 $a$ 有两种 BC 颜色的可见内邻点。见 [`innerWay.neighbor`](Lean/ThirteenSmallControlBoth.lean#L61)、[`inside_both`](Lean/ThirteenSmallControlBoth.lean#L71)。

从含 $c$ 的有向余边面取其内点 $w$，再取一个邻接 $a$ 的可见内点 $u$，使 $u,w$ 在该行同色。它们不同，否则从同一内点接到两个已经外通的点，会给双色树制造绕路。同色又使它们不相邻，见 [`bothInside.fork`](Lean/ThirteenSmallControlFort.lean#L74)。

假设有边 $xy$ 发生抵消。两张面为 $(r,x,y)$ 和 $(s,y,x)$。若 $r=s$，同一面可以和反向面一起删掉。若 $r,s$ 相邻，就有一个可见第四点同时邻接面上三个角，违反 [`no_fourth`](Lean/ThirteenSmallControlFourth.lean#L59)。这个结论利用最短表的几何约束，不能仅凭平面性排除四点团。

这样又得到一对不同且不相邻的可见内点 $r,s$。从 $u$ 到 $w$ 的分量内路径即使曾经走出面表，也能由[路径替换定理](hidden-paths.md)留在可见点里。至多三点连通，两个不相邻的点之间只能经过第三点，唯一的不相邻点对就是两端。由 [`covered3.middle`](Lean/ThirteenSmallControlPair.lean#L41) 和 [`covered3.pair`](Lean/ThirteenSmallControlPair.lean#L55)，

$$\{r,s\}=\{u,w\}.$$

## 三　一条四步内路和两批十步记录

$x,y$ 的颜色为 A 和 D。取其中与 $a,c$ 同色的那个，记作 $h$。由于上一步给出的是同一对物理点，$h$ 同时邻接 $u,w$。于是有四步路

$$a\;-\;u\;-\;h\;-\;w\;-\;c.$$

两个 BC 点都在 $J$ 内且同色，三个 AD 点同色。按[纯内路约束](two-options.md)，这种连接禁止 $a,c$ 在任何行任何分组中外接，与所选的那一次外接冲突。见 [`inner_four`](Lean/ThirteenSmallControlFort.lean#L52)、[`bothInside.survive`](Lean/ThirteenSmallControlCancel.lean#L55)、[`binaryRing.clean`](Lean/ThirteenSmallControlTen.lean#L52)。

所以抵消不可能发生。现在才得到

$$T=|E|+|F|\le6+4=10.$$

这与两批十步记录的总环量分别为 2 所要求的 [$T\ge12$](Lean/ThirteenStarBudget.lean#L61) 冲突。见 [`moves.at_most_ten`](Lean/ThirteenSmallControlTen.lean#L72)。

这里的 $T$ 是三块分支中的接触面数，和最初问题里的[十二个对边出现位置](twelve-defect.md)分别计数。四点及更多时可能出现多对不相邻内点，不能沿用第二节的唯一性。本文没有排除所有固定配对，也没有推出一般四色结论。

[Lean 声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
