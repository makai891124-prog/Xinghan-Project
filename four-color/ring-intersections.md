# 三个非分离圈能否共用一条边

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [五轮构造](wheel-table.md) · [两行检验](integer-tests.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

要从禁子式条件恢复三角形填充，还需要解决补弦问题。第一步是找一组既能读出整数环流，又不会把同一条边用得太多的圈。

取一张有限支撑的平面图。这里“平面”始终按[禁子式](Lean/Reduction.lean)定义。沿用[非分离圈](peripheral.md)的约定，圈简单、无弦，删去其顶点后余部非空连通。两个这样的圈，只要顶点集相同就计作一个。下面把“圈”限于这类圈。

**[`at_most_two`](Lean/ThirteenMeetingsResult.lean#L22)　若支撑内每点至少有三个邻点，则每条实边最多属于两个不同的圈。** 绕路允许复用，最重要的是在同一张图上同时保留所有避开条件。

## 一　为什么沿圈的共同部分不能断开

设 $D$ 是一个圈，$K$ 是一块连通的顶点集，支撑中它的补集也连通。若 $a,b$ 都在 $K\cap D$，[`intersection`](Lean/ThirteenExcursionCommon.lean#L46) 给出一条完全在交集中连接两点的路。

假设交集断开。沿 $K$ 中的一条路，从交集一个分量走向另一个分量。截出离开 $D$ 又回到 $D$ 的一段，内点都不在 $D$。其两个端点仍不能在交集内接起。见 [`goes_outside`](Lean/ThirteenExcursionLeave.lean#L48)、[`excursion.take`](Lean/ThirteenExcursionBridge.lean#L49)。这一步要截取合适的一段，整条路可能来回出入多次。

沿 $D$ 的两个方向接起这两个端点，每一段都得经过某个不在 $K$ 中的点。选出这两个点，用 $K$ 的补集把它们接起来。两条连接路的接触位置在圈上交替出现。第二条路若多次碰圈，再截取一个从一侧跨到另一侧的段。两条路属于相反的区域，内点互不相交。

因为 $D$ 的外部连通，可以在外部延长一块直到它接触另一块。将圈分成四个相邻的连通段，再与圈外的两块一起收缩，得到 $K_{3,3}$ 子式。见 [`interlace`](Lean/ThirteenCollapseInterlace.lean#L21)、[`no_alternation`](Lean/ThirteenExcursionInterlace.lean#L22)、[`cannot_cross`](Lean/ThirteenExcursionCross.lean#L36)。这里的“外部”只指删圈后留下的顶点，没有指定平面上哪一侧是外面。

## 二　两个圈若在一个角上相同

假设 $D,E$ 共用 $xa,xb$ 两条不同的边。取 $K=E\setminus\{x\}$。它连通。其补集由圈 $E$ 外部加上 $x$ 组成，也连通，因为 $x$ 至少有三个邻点，圈无弦，必有一个邻点在 $E$ 外。见 [`punctured`](Lean/ThirteenMeetingsForce.lean#L30)。

由上一节，$a,b$ 可在 $D\cap K$ 内接起。删去 $x$ 后，沿无弦圈 $D$ 从 $a$ 到 $b$ 不能抄近路，每个其余顶点都必经。于是 $D$ 的顶点全在 $E$ 中。互换两个圈得相等。见 [`no_shortcut`](Lean/ThirteenMeetingsShortcut.lean#L38) 和 [`same_of_corner`](Lean/ThirteenMeetingsCorner.lean#L42)。

再对 $K=E$ 用一次交集连通性。若两个不同的圈共用边 $xy$，就不可能再有第三个公共点，否则交集中通往该点的路会给出一个公共角。这是 [`common_ends`](Lean/ThirteenMeetingsEnds.lean#L28)。

## 三　把三条余段放在同一次收缩中

假设三个不同的圈共用 $xy$。删去 $x,y$ 后，三个非空余段各自连通，彼此不交，且都接触 $x,y$。见 [`part_rest`](Lean/ThirteenMeetingsPart.lean#L21)、[`parted`](Lean/ThirteenMeetingsPart.lean#L39)。用 [`pack`](Lean/ThirteenCollapsePack.lean#L27) 同时把它们收成 $a,b,c$，固定 $x,y$。

| 在原图中使用的连通性 | 收缩后得到的路 | 必须避开的点 |
|---|---|---|
| 删第三个圈后连通 | $a$ 到 $b$ | $x,y,c$ |
| 删第一个圈后连通 | $b$ 到 $c$ | $x,y,a$ |
| 删第二个圈后连通 | $a$ 到 $c$ | $x,y,b$ |

原路可能经过不同余段很多次。[`outside_fibre`](Lean/ThirteenMeetingsRow.lean#L45) 检查每个像点的原像，[`sent_avoid`](Lean/ThirteenMeetingsSent.lean#L34) 因此能保留表中三项避点要求。三条路可以有公共顶点或连续的公共路段。[三路禁形](Lean/ThirteenCrossThree.lean#L18)正好接受这样的数据，推出矛盾。

这个结论限制的是一组圈能怎样共用实边。若要把它作为检验表，还要防止只漏掉一行就漏掉一个非零整数环流。[下一节](integer-tests.md)证明这两种要求能同时做到。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
