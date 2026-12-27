# 沿共边传播，为什么每张面恰好带一个单位？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [最短面表](minimal-surface.md) · [跨组接点](gate-sync.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

**在原图上挑好一张最短有向面表后，每个实际三角面沿自己的方向恰有一个净单位。** 若 $(u,a,b)$ 在表里出现，允许循环移动起点，则

$$
\Phi_u(a,b)=1,\qquad \Phi_u(b,a)=-1.
$$

而且没有另一张相反的出现来抵消它，正向也不重复。每条出现在表里的内边两侧各有一个不同的第三点。五圈边只有内侧一个。见 [`positive_face`](Lean/ThirteenCorePositive.lean#L50)、[`no_reverse`](Lean/ThirteenCorePositive.lean#L33)、[`link_nodup`](Lean/ThirteenCoreDistinct.lean#L63)、[`opposite_third`](Lean/ThirteenCoreThird.lean#L39)。这一部分只需要平面五圈和一张有向面表。没有使用三块反设、颜色、回返或邻点沿面连通条件。

[上一节](minimal-surface.md)先对整数净量作配对，实际有多少张重复面仍然保留在表里。本篇从五圈的一个单位出发，证明它怎样传到每一张面。最后两节回到三块情形，给出改换配对的代价。

## 一　用同一个轮心检验三个第三点

称出现在表中至少一张面上的点为可见点。先添回轮心 $v$。取删轮心图中的任意三角形 $T$。所有不在 $T$ 中的五席都和轮心直接相连。凡在整图中避开 $T$ 仍到不了轮心的部分，都可用[上一节的收映](minimal-surface.md)压到 $T$ 上。它不会碰到需要固定的五席。若里面有可见点，选取合适的角就会缩短表。

因此，任何在 $T$ 外的可见点，在整图上都有一条避开 $T$ 的路通向轮心，见 [`hub_path`](Lean/ThirteenCoreHub.lean#L28)。这里要保留“整图”两字。后面真正需要删掉轮心走路时，还要另证。

若同一条实边 $xy$ 有三个不同的可见公共邻点 $a,b,c$，取 $T=xyc$。拼起 $a,b$ 各自到轮心的路，就给出一条绕过 $x,y,c$ 的路。另两对同理。三种绕行同时成立，违反[平面三路分离](cross-forest.md)。所以**即使三个三角形未必列入表**，这样的公共邻点也至多两个。见 [`around_pair`](Lean/ThirteenCoreHub.lean#L60)、[`two_corners`](Lean/ThirteenCoreTwo.lean#L34)。

若 $xy$ 本身是五圈边，轮心也同时邻接 $x,y$。假设有两个可见公共邻点 $a,b$。要在这三个点 $v,a,b$ 上用三路分离，唯一的新困难是从 $a$ 到 $b$ 必须绕开 $v,x,y$。删去相邻两席后，剩下三席仍沿五圈相通，故在删轮心图上用 $x,y$ 作收映的接缝即可。见 [`rim_arc`](Lean/ThirteenCoreRim.lean#L28)、[`rim_link`](Lean/ThirteenCoreRim.lean#L47)、[`single_rim`](Lean/ThirteenCoreOne.lean#L43)。

## 二　从一条边的整数式得到传播

固定一条边 $xy$。若可能带来贡献的第三点只有 $a,b$，面表的边界条件就成为

$$
\Phi_a(x,y)+\Phi_b(x,y)=\Phi_{\partial}(x,y).
$$

$\Phi_{\partial}$ 是五圈沿此方向的净次数。有两个不同可见公共邻点时此边必在五圈以外，所以两项严格反号。只有一处公共邻点的五圈边，沿五圈正向的值是 $+1$。这时可以把轮心写成第二个候选点，轮心不出现在表中，贡献为零。见 [`sum_pair`](Lean/ThirteenCoreSum.lean#L57)、[`balance_pair`](Lean/ThirteenCoreSum.lean#L75)、[`rim_value`](Lean/ThirteenCoreUnit.lean#L55)、[`interior_pair`](Lean/ThirteenCoreUnit.lean#L63)。

把三角面的起点循环移动，整数不变，见 [`charge.rotate`](Lean/ThirteenCoreCharge.lean#L46)。于是共享一条边的两张出现，无论第三点是否相同，净次数的绝对值都相同。将绝对值偏离 1 的全部出现标出，包括净次数为零的出现。它们满足两条性质。

1. 任何被标出的面都不碰五圈边。
2. 任何与标出面共边的出现也被标出。

这正是 [`exceptional_shut`](Lean/ThirteenCoreSpread.lean#L60)。接下来不假定面表已经沿共边连通。把标出面一起删掉。任一有向边的出现要么全部保留，要么全被删去，后一种情形的边界净次数为零。所以新表仍满足原来的五圈边界，所有面仍由实边组成。若删去至少一张，就与最短性矛盾。一般形式见 [`shut.shrink`](Lean/ThirteenCoreShut.lean#L63) 和 [`shut.empty`](Lean/ThirteenCoreShut.lean#L75)，应用见 [`cyclic_unit`](Lean/ThirteenCoreSpread.lean#L74)。

还需防止正向两份、反向一份恰好留下一个单位。若有正反两份，直接从列表中各取走一次也保持边界，再次违反最短性。于是正向净量为 $+1$，有向邻边表没有重复。由公共邻点上界和内边平衡，反向必有唯一的另一个第三点。见 [`remove_two`](Lean/ThirteenCoreRemove.lean#L54)、[`one_third`](Lean/ThirteenCoreThird.lean#L30)、[`second_seen`](Lean/ThirteenCoreThird.lean#L53)。

## 三　配对现在直接作用于物理三角面

以下给定前篇的外侧自由 BC 分量 $J$ 和跨组边逐行取等条件。把一张恰有一个控制点的有向面写成 $U=(u,a,b)$，把控制点放在最前，称 $ab$ 为对边。外面两点必为 A、D 各一。按一行 $\sigma$ 与一个分组 $k$ 选出回应面

$$
W=(w,e,d),\qquad a\sim_{\sigma,k}d,\qquad b\sim_{\sigma,k}e.
$$

这里 $\sim$ 是在控制分量以外、临时加边 $ps$ 的图上，属于同一个外部双色连通块。注意 $d,e$ 在回应面的书写顺序已经反转。前篇的整数反号与本篇的单位性给出实际面上的唯一配对。见 [`face_pair`](Lean/ThirteenCoreFaces.lean#L51)、[`edgePort`](Lean/ThirteenCoreMates.lean#L51)、[`mates`](Lean/ThirteenCoreMates.lean#L55)、[`mates.swap`](Lean/ThirteenCoreMates.lean#L63)、[`mates.unique`](Lean/ThirteenCoreMates.lean#L75)。

若另一面的第三点 $z$ 也在 $J$，取 $d=a,e=b$，两条零长度的外路就够了。因而每一行、两套分组都必须选中 $(z,b,a)$。即便只知道 $z$ 可见并接到 $a,b$，第一、二节也会把第三点定到这一面上，见 [`face_shared`](Lean/ThirteenCoreFaces.lean#L64)。

## 四　一处改配至少要用四条不同的对边

把一行与一套分组合称一次选择。若没有一张回应面能同时适用于所有选择，就说 $U$ 会改配，见 [`moves`](Lean/ThirteenCoreFixed.lean#L55)。取一次选择 $\alpha$，将 $U$ 配给 $W$。换一个给出不同回应的选择 $\beta$，把 $U$ 配给 $Z$。再用 $\beta$ 配 $W$，得到 $T$。

$$
Z \ \xleftrightarrow{\ \beta\ }\ U\
 \xleftrightarrow{\ \alpha\ }\ W\
 \xleftrightarrow{\ \beta\ }\ T .
$$

配对是无不动点对合，所以四面两两不同。若其中任一面具有全局固定搭档，沿上图倒走，$U$ 也会固定。四面都会改配。若有两条对边同向重合，唯一第三点要求这两面相同。若反向重合，第三节要求它们永远互配。故四条**无向物理边**也两两不同。见 [`mates.pass`](Lean/ThirteenCoreFixed.lean#L75)、[`moves.four`](Lean/ThirteenCoreFour.lean#L51)、[`moves.four_edges`](Lean/ThirteenCoreFour.lean#L75)。

至多一条是五圈边，只有 $tp$ 可能。因此至少三条边在原图中确有另一面。另一面的第三点不能在 $J$ 内，又同时邻接 A、D，所以属于另一个 BC 分量。见 [`edgePort.side`](Lean/ThirteenCoreAway.lean#L51)、[`moves.away`](Lean/ThirteenCoreAway.lean#L69)、[`moves.three_across`](Lean/ThirteenCoreThree.lean#L68)。三个第三点可以复用，未计作三个不同分量。

这四条边是改配所需的新下界，与[十二项问题中余下的四次出现](exact-slots.md)计数对象不同。下一节[沿一条实际路找第三个交接点](gate-sync.md)，检验两套分组何时必须同步。三块反设的接入见 [`three_routed`](Lean/ThirteenCoreResult.lean#L79)。本篇没有对平面图分类，使用有向面表、路径、整数和逻辑推理。复核见[研究首页](README.md)。
