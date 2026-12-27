# 六圈上可以轮流使用三种配对吗？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [六圈](six-cycle.md) · [全行同步](all-rows.md) · [交接点](gate-sync.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

**不能。只要出现改配，就存在一种不随行变化的六点命名，使所有行的两种分组都只能在下表的两种状态中选择。两种状态各自在某处出现。** 这里沿用[六圈定理](six-cycle.md)的前提，正反抵消后的余边或其端点至多六个。

沿正方向把点依次命名为 $a,b,c,d,e,f$。同色的两批是 $a,c,e$ 和 $d,f,b$。A、D 可以对调。符号 $\sim$ 表示该行该分组中，在 $J$ 外连通。

| 状态 | 第一批仅有的相通对 | 第二批仅有的相通对 | 有向余边的配对 |
|---|---|---|---|
| 一 | $a\sim c$ | $d\sim f$ | $ab\leftrightarrow bc$、$cd\leftrightarrow fa$、$ef\leftrightarrow de$ |
| 二 | $c\sim e$ | $f\sim b$ | $ab\leftrightarrow fa$、$cd\leftrightarrow de$、$ef\leftrightarrow bc$ |

$e,a$ 与 $b,d$ 永远无法在外部接通。更强的是，对**每一行**，在 AB、DC 和 AC、BD 两种分组里，这两对点各有一条同层的内路，沿途所有 BC 顶点都属于 $J$。

形式入口为 [`moves.switched`](Lean/ThirteenSplitResult.lean#L59)，完整量词见 [`switched`](Lean/ThirteenSplitResult.lean#L52)。定理直接给出六圈、两批内的互斥关系、同步等价式和四条路的存在性。表中最后一列由前两列及[一个有向块对上一条余边](Lean/ThirteenHexagonSingle.lean)读出。它列出了逻辑后果，没有把两种图形作为分类输入。实际状态由外部连通关系决定，尚未证明哪个时刻会选中哪一种。

## 一　一条内路如何约束所有实现

一条纯内段指同层路，每个 BC 点在 $J$ 中，所用 AD 点都有同层内邻点。纯外段指各条边的 BC 端都在 $J$ 外。虚边仍按前篇处理。

取两个不同的 AD 外邻点。假设有一行、一种分组，用纯内段把它们相接。则它们在所有实现、两种分组中都无法外接，这在下文称为**永久分开**。见 [`innerWay`](Lean/ThirteenSplitBarrier.lean#L52)、[`barred`](Lean/ThirteenSplitBarrier.lean#L59)、[`innerWay.barrier`](Lean/ThirteenSplitBarrier.lean#L79)。

为证明这点，反设在另一行能外接。使用[拷贝外邻位的办法](all-rows.md)，保留这条外部联系，同时让它所在行的所有外邻点的同色关系与内路所在行对齐。若入口颜色相反，按其余接触点是否自由，选择先翻自由 AD 位的行。见 [`bank.reversed`](Lean/ThirteenSplitAlign.lean#L52)、[`bank.align`](Lean/ThirteenSplitAlign.lean#L63)。再只调整控制位，把内路上所有 BC 点在同一行中送到外路用的搭配色。两条路的 BC 点集合不相交，内路会给外路所在的双色树制造绕行。见 [`innerWay.conflict`](Lean/ThirteenSplitBarrier.lean#L62)。

## 二　允许在同一个点反复换手

给定一行、一种分组和一个 AD 颜色。只看这种颜色的余边端点。任取两点，用[表内同层通路](visible-paths.md)连接。沿途每条边都有 BC 端，据此区分内段和外段。每次内外交接处都是表内交接点，因而也是同色余边端点。见 [`meet_bloc`](Lean/ThirteenSplitBloc.lean#L56)。

取一个关于点的命题，只要它能沿任意纯内段、纯外段从一个同色余边端点传到另一个，就能沿整条路传递。证明对任意有限走法归纳，只需保留上一次交接点和至今还没有换手的那段路，见 [`invariant`](Lean/ThirteenSplitInvariant.lean#L34)、[`bloc.extend`](Lean/ThirteenSplitBloc.lean#L71)。不需要路径不相交，也不必假设每个顶点只访问一次。

这给出了一个不限圈长的结果。若将这些同色端点分成两批非空集合，必有一对跨批端点满足下面一项。

- 这一层能沿外路接通。
- 这一层能沿内路接通，因而在所有行中永久分开。

见 [`bloc.cross`](Lean/ThirteenSplitCut.lean#L52)。取其中一批为某个外部连通块的全部同色余边端点，便排除了第一种。于是只要这一批同色端点没有全部外接在一起，就有一对永久分开，见 [`bloc.separated`](Lean/ThirteenSplitCut.lean#L69)。这对点可以与最初用来观察断开的两点不同。

## 三　三对之间的量词顺序

设同色余边端点恰为 $a,c,e$，且这批点在所有行中都保持为一批。

- 若三对分别在某处可以外接，第二节就不允许它们在任何一行分开。三对必须每次同时接通。见 [`triadSet.all`](Lean/ThirteenSplitOptions.lean#L52)。
- 若在某一层三对都无法外接，第二节每一段有效的传递只能走内段。内段可以首尾串接，所以三对都永久分开。见 [`bloc.isolated`](Lean/ThirteenSplitIsolated.lean#L52) 和 [`triadSet.any`](Lean/ThirteenSplitTriad.lean#L76)。
- 若 $a,c$ 曾经接通又断开，另两对中必有一对可接通，还有一对必须永久分开。每次都要接通一对。若接通两对，传递性会使第三对也相通，产生矛盾。见 [`triadSet.two_options`](Lean/ThirteenSplitOptions.lean#L79)。

## 四　为什么两批必须同步

任何改配都会使一对同色余边端点丢失原有外部联系，见 [`moves.gap`](Lean/ThirteenSplitGap.lean#L52)。在六圈中，必要时调换这一对的书写顺序，它们相隔正好一步中间点。每隔一点取出的三点在所有行里都构成一批，见 [`jump.on_ring`](Lean/ThirteenSplitGap.lean#L70) 与 [`ring_triad`](Lean/ThirteenSplitRing.lean#L52)。沿圈旋转起点，使永久分开的那一对写作 $e,a$。于是第一批的关系为

$$
e\not\sim a,\qquad a\sim c\ \Longleftrightarrow\ c\not\sim e.
$$

由[六圈的局部等价式](six-cycle.md)，有

$$
b\sim d\ \Longleftrightarrow\ c\not\sim e\ \land\ a\not\sim c.
$$

右边永远不成立。同一等价式再沿圈移两次，得到 $d\sim f$ 当且仅当 $a\sim c$，$f\sim b$ 当且仅当 $c\sim e$。这就是开头表中的同步。见 [`moves.binary`](Lean/ThirteenSplitBinary.lean#L60)、[`binaryRing.sync`](Lean/ThirteenSplitSync.lean#L52) 与 [`binaryRing.other`](Lean/ThirteenSplitSync.lean#L66)。

最后固定任一行与分组，取 $a$ 所在外部块为第二节的第一批。$e$ 在另一侧。跨批的纯内段只能以 $a,e$ 为端点，因为这一组三点中只有它们永久分开。另一组三点同理。见 [`binaryTriple.inside`](Lean/ThirteenSplitInside.lean#L52)、[`binaryRing.paths`](Lean/ThirteenSplitInside.lean#L72)。三块反设接入见 [`three_binary`](Lean/ThirteenSplitResult.lean#L88)。

这一步将不同实现中的外部读数压到两种选择，同时保留了必须在各实现中存在的内路。仍需把这些内路的空间接触与十个时刻的整数环绕联系起来。一般四色证明尚未完成。

[三点控制的后续证明](small-control.md)用两批十步环量排除表内至多三个控制点时的六圈改配。[表内外路径](hidden-paths.md)与[回返记录](table-core.md)证明所用表内路径确实能保留同一顶点的时间读数。
