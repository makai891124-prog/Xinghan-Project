# 交点能否藏到面表没有记录的地方？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [全行同步](all-rows.md) · [四组双色路](cross-forest.md) · [最短面表](minimal-surface.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

**若两端在同一张最短表中出现，可以把同层通路全部放回表内。** 用到临时接根边 $ps$ 时，只需额外允许这一条边。更强的是，端点都在表中出现的每一条 AD 与 BC 之间的实边，也必在原表中出现。见 [`visible_path`](Lean/ThirteenSupportRoute.lean#L52)、[`cross_on_table`](Lean/ThirteenSupportCross.lean#L52)。

这里称在某个三角面里出现的顶点为可见点。我们没有规定面表收录所有顶点或所有边。以下固定大块，在[四组双色层逐行取等](cross-forest.md)的条件下，选一次最短表，之后所有行和所有分组都用这一张表。最短性针对原五圈的全部有向面表，不能保证保留另一张表的十二项计数。

## 一　为什么要把五圈临时改成四圈

五圈 $p,q,r,s,t$ 的初色是 $A,B,A,C,D$。AB 路的两个 A 根可以沿 $p,q,r$ 相接。若要把 AC 也看成一个连通的层，我们在删轮心图上临时加边 $ps$。给面表最前方补一张有向三角面 $(p,t,s)$，于是原有的 $st,tp$ 被反向抵消，外边界只剩 $pq,qr,rs,sp$。见 [`cap`](Lean/ThirteenSupportCap.lean#L30)、[`boundary4`](Lean/ThirteenSupportCap.lean#L36)。

这条边必须是新边。如果 $ps$ 原来就在，补边前后跨组边数不变，与分别取等的 $2n-5$ 和 $2n-4$ 矛盾。五席原本就在表内。补面不增加可见点，除 $ps$ 外，补面提供的两条边原本就在表中。见 [`no_ps`](Lean/ThirteenSupportBorder.lean#L51)、[`cap_seen`](Lean/ThirteenSupportSeen.lean#L51)、[`cap_real`](Lean/ThirteenSupportSeen.lean#L64)。

| 分组 | 选定层 | 四圈上这一层的席位 | 表内接法 |
|---|---|---|---|
| 一 | AB | $p,q,r$ | $p,q,r$ |
| 一 | DC | $s$ | 留在 $s$ |
| 二 | AC | $p,r,s$ | $r,s,p$ |
| 二 | BD | $q$ | 留在 $q$ |

$D$ 色席 $t$ 在补面后的表内，已离开四圈外边界。表内接法见 [`join_rim`](Lean/ThirteenSupportRim.lean#L57)、[`lane_border`](Lean/ThirteenSupportLane.lean#L64)。临时边只是一项辅助构造，不把它解释成原图中的交点。

## 二　用整数守恒封住没有接到边界的部分

给三角面作任意真假标记。把选中面三边的有向出现相加，得到反对称整数净量 $W$。下面三件事不依赖顶点总数。

1. **沿任意割，净流出为零。** 每张面绕一周回到起点。若所有非零边都在一片森林中，删去一条非零边，取其中一端能到达的集合。割上只剩这一条非零边，与净流出为零矛盾。见 [`circulation`](Lean/ThirteenSupportQuiet.lean#L33)、[`forest.quiet`](Lean/ThirteenSupportQuiet.lean#L47)。
2. **选中部分的每一条边净量都为零，就一张面也没选。** 在原表中，否则删去这一部分会得到同边界的更短面表。在补面后的表中，唯一新边 $ps$ 先保证新增面未选，再回到原表。见 [`minimalFlow.of_min`](Lean/ThirteenSupportMinimal.lean#L54)、[`minimalFlow.front`](Lean/ThirteenSupportMinimal.lean#L65)、[`cap_min`](Lean/ThirteenSupportBorder.lean#L80)。
3. **只要接触所选层的边都在选中部分内抵消，也一张面都没选。** 因为余下的非零边只能落在另一层，而另一层无圈。这里有一个方便检查的充分条件。选中面若有一边碰到本层，则此边在全表的净量须为零，且所有共用此边的面一并选中。见 [`carry.no_boundary`](Lean/ThirteenSupportCarry.lean#L45)、[`carry.none`](Lean/ThirteenSupportCarry.lean#L57)、[`forest_other`](Lean/ThirteenSupportLane.lean#L58)。

固定一层，从第一节的根出发，只沿表中出现的同层边走。若有可见点走不到，就标记全部含这种点的面。一张面里同层的点两两相邻，所以它们要么都能走到，要么都走不到。于是共边只要碰到本层，标记就能跨过去。如果这样的边在全表净量非零，它必在四圈上，其本层端点早就能走到。第三条排除了整个被标记部分。于是同层的全部可见点都能在表内接通。见 [`all_reached`](Lean/ThirteenSupportPart.lean#L67)、[`all_join`](Lean/ThirteenSupportPath.lean#L43)。

## 三　从同层通路回到原图的实边

设 $a,b$ 是同层可见点，原图还有一条实边 $ab$。若表内没有这条边，刚刚得到的路就绕开了它，和该层没有双色圈矛盾。见 [`every_edge`](Lean/ThirteenSupportPath.lean#L54)、[`lane_edge`](Lean/ThirteenSupportRoute.lean#L60)、[`junction_face`](Lean/ThirteenSupportRoute.lean#L68)。

每条跨组边的颜色对一定是 AB、AC、DB、DC 中的一种。在两种分组中恰有一种让两个端点处于同层。故这个结论覆盖了所有两端可见的跨组边。它没有自动覆盖 AD 边或 BC 边。

再看[失去外部连通的两端](all-rows.md)。若这两个端点可见，且两行在 $J$ 的外邻点上保留同色关系，则可以把“任一允许走通的顶点集合”具体取为原表的可见点集合。新发现的同色第三点和接触它的内外两点都在这个集合里。两条邻边如为实边，必出现在原表。见 [`port_path`](Lean/ThirteenSupportRoute.lean#L76)、[`jump.visible`](Lean/ThirteenSupportCross.lean#L73)。前篇用于比较任意两行的整翻与拷贝不改变面表，因而可以在适当的中间行使用这条结论。

接入三块反设见 [`three_visible`](Lean/ThirteenSupportResult.lean#L74)。本篇没有使用图分类或路径枚举。尚须把“两个邻边都出现”推进到“在它们之间发生一次留下非零净量的交接”，并核对回返时刻的读数。一般四色证明未完成。

后续已证明[同一顶点周围的表内邻边沿面相连](active-links.md)，并将改配时正反抵消后的六条边归结为[一个有向六圈](six-cycle.md)和[跨行的两种选择](two-options.md)。
