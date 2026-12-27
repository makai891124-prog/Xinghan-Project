# 只观察一行，能确定所有行的回应面吗？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [交接点](gate-sync.md) · [最短面表](minimal-surface.md) · [表内通路](visible-paths.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

**可以，只要在某一行里，A 色交接点与 D 色交接点各至多两个。** 同一张最短表、同一外侧自由 BC 分量 $J$，任意有向接触面 $U$ 在所有初始实现和两种分组中都选中同一张回应面 $W$。固定的是有向面本身，包括三个顶点。连接它们所走的路可以随行改变。

这里的“行”只在一块内变化，保持 AD 与 BC 的划分，允许各个自由分量独立翻向。沿用[四组双色路取等](cross-forest.md)、五圈、平面性和[最短面表](minimal-surface.md)的条件，另用删轮心图的三角形生成闭走条件。交接点指同时邻接 $J$ 内外 BC 点的 AD 点。见 [`mates.all_rows`](Lean/ThirteenInterfaceGlobal.lean#L51)、[`one_row`](Lean/ThirteenInterfaceGlobal.lean#L62)、[`allFixed`](Lean/ThirteenInterfaceResult.lean#L51)。两种分组分别是 AB 与 DC、AC 与 BD，临时加边 $ps$ 连接两处 A 根。

## 一　两条路共享的量

设外邻点 $a,b$ 在旧行旧分组中有一条不经过 $J$ 的同层路，在新行新分组中失去这一联系。前篇要求外邻点的读数不变。我们先把这一要求减弱到**外邻点之间的同色关系不变**，允许把它们的 A、D 全部对换。

新层中 $a,b$ 仍同色。取一条新路，假设它没有第三个同色交接点。按[前篇的截路论证](gate-sync.md)，或者有不碰 $J$ 的新路，或者有一条路上所有 BC 点都在 $J$。后一种情形下，路上每个 AD 点都邻接 $J$，在旧行里也都与 $a$ 同色。以旧行为底，只调整 $J$ 的一个方向位，就能让整条内路落到旧层中。旧外路不变，两条路会绕过某条不可绕过的边。故第三点必存在。见 [`sameClasses`](Lean/ThirteenInterfaceClasses.lean#L51)、[`match_inner`](Lean/ThirteenInterfaceClasses.lean#L72)、[`jump.by_classes`](Lean/ThirteenInterfaceClassJump.lean#L51)、[`jump.class_wide`](Lean/ThirteenInterfaceClassJump.lean#L79)。

这个结论保留了旧行的三点同色。只知道新行出现三点同色，不足以检验旧行的计数上界。

## 二　在不同外邻点之间，哪些方向可以真地分开选？

取 $a$ 所在的 AD 连通分量 $I$。给从 $J$ 到 $I$ 的边赋 $+1$，反向赋 $-1$，其余边赋零。每个三角形至少有两点属于同一组，这两个相邻点在该组内连通。所以三边的赋值之和为零，见 [`closed_mark`](Lean/ThirteenInterfaceMark.lean#L31)。由三角形生成闭走，存在整数顶点势，赋值是势差。

若 $a,b$ 都邻接 $J$ 且有路在 $J$ 外相通，势在这条外路上不变，在 $J$ 内的一条连接路上也不变。两条进出边的势差因而相同。通向 $a$ 的差为 $+1$，通向 $b$ 的也必须为 $+1$。所以 $b\in I$。若外路使用临时边 $ps$，在这一步把它换成五圈上的 $p,t,s$，三席全都在 $J$ 外。这里仅需避开 $J$，替换段不必保持原来的双色搭配。见 [`marked_exit`](Lean/ThirteenInterfaceMark.lean#L49)、[`off_cut`](Lean/ThirteenInterfaceGroup.lean#L64)、[`nearJ.same_group`](Lean/ThirteenInterfaceGroup.lean#L78)。

现在可以拼一份真实实现。凡接触 $J$ 的自由 AD 分量，从指定行拷贝整个位，其余位都采用目标行。如果指定行与目标行在 $a$ 处相同，那么从 $a$ 在 $J$ 外能走到的每一个点都保持目标行读数。理由是能走到且被拷贝的位必属于上面同一个 $I$。于是整片外部的路径存在性双向保留。见 [`copyNear`](Lean/ThirteenInterfaceCopy.lean#L54)、[`keep_side`](Lean/ThirteenInterfaceSide.lean#L51)、[`copy_bank`](Lean/ThirteenInterfaceSide.lean#L83)。

## 三　消去两行之间的限制

以下三种情形都保留“旧行连通、新行失去联系”这一事实。

| $a$ 的读数和邻点自由度 | 选取实现的办法 |
|---|---|
| 两行在 $a$ 处相同 | 把旧行接触 $J$ 的位拷给新行。新行的外部可达性不变，所有外邻点对齐旧行。见 [`jump.keep`](Lean/ThirteenInterfaceEnd.lean#L51)。 |
| 两行在 $a$ 处不同，外邻点全部自由 | 把旧行自由 AD 位先整翻，再拷给新行。所有外邻点都与旧行相反，同色关系保留。见 [`reverse_classes`](Lean/ThirteenInterfaceReverse.lean#L80)、[`jump.free`](Lean/ThirteenInterfaceFree.lean#L60)。 |
| 两行在 $a$ 处不同，另有固定外邻点 | 从 $a$ 在 $J$ 外能走到的点全都自由。对新行整翻自由 AD 位，同时换到另一种分组，这片区域的层号整体取反，连通关系保留。再按第一种办法拷贝。见 [`nearJ.outer_free`](Lean/ThirteenInterfaceExchange.lean#L55)、[`reversed_pair`](Lean/ThirteenInterfaceExchange.lean#L68)、[`jump.pinned`](Lean/ThirteenInterfaceUniversal.lean#L60)。 |

最后一行为何能断言“全都自由”？若可到达一个固定点，沿其同组路径可走到五圈。该路径不碰自由分量 $J$。另一个固定外邻点也能这样走到五圈，沿五圈接通，就使它和 $a$ 同属一个 AD 分量。固定与可变发生矛盾。见 [`pin_reaches_seat`](Lean/ThirteenInterfaceFree.lean#L68)、[`same_pinned`](Lean/ThirteenInterfaceExchange.lean#L51)。

因此只要有一次这样的连通改变，在**原先那一行**里就有三个不同的同色交接点，见 [`jump.unrestricted`](Lean/ThirteenInterfaceUniversal.lean#L70)。若换了回应面，旧配对的两组端点中至少一组失去了原有连通关系。任选一行作旧行，第一节的计数条件便足以排除所有改配。

## 四　改配时还需要另一色的两个交接点

对所有中心在 $J$ 且另外两点在外的面，取外邻点间的有向边，反向抵消，记剩下的净次数为 $C(a,b)$，见 [`current`](Lean/ThirteenInterfaceCurrent.lean#L51)。它具有三个性质。

1. 在每一点的流出净量之和为零。试验势可取任意集合的指示函数，见 [`at_source`](Lean/ThirteenInterfaceTrace.lean#L31)。
2. 非零边在正向恰有一个单位。若一条对边两侧的第三点都在 $J$ 内，就彼此抵消。这两面必互相配对，不能参与改配。见 [`trace_one`](Lean/ThirteenInterfaceOne.lean#L35)、[`moves.live_edge`](Lean/ThirteenInterfaceCurrent.lean#L54)。
3. 非零边的两端都是交接点。若它在五圈上，只可能是 $tp$，此时从两侧沿五圈找外部邻点。见 [`current.gates`](Lean/ThirteenInterfaceCurrent.lean#L77)。

一条非零边在任一端都迫使另一条非零边。两端异色，所以另一色至少有两个不同的交接点。连同上一节的三点，改配迫使每一行都有至少五个不同的交接点。见 [`another_edge`](Lean/ThirteenInterfaceTrace.lean#L50)、[`current.two_off`](Lean/ThirteenInterfaceOther.lean#L64)、[`moves.five`](Lean/ThirteenInterfaceFive.lean#L57)。于是**整张图上交接点总数至多四个时，无需挑选一行，配对必定固定**，见 [`four_fixed`](Lean/ThirteenInterfaceResult.lean#L64)。

三块反设下的接入见 [`three_global`](Lean/ThirteenInterfaceResult.lean#L78)。这里尚未证明初色不变的空间配对必然传递给十时刻中的两个观察位置。[下一篇](visible-paths.md)把通路与交点落回实际面表。本篇没有读入图的分类表。一般四色证明尚未完成。
