# 控制分量有多个入口，净次数还能怎样配对？

[后续的最短面表证明](minimal-surface.md)已允许任意多个割点，仍得到非零回应的唯一性与逐值反号。

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [推演总览](two-halvings.md) · [单边排除](single-edge.md) · [两端传递](integer-shore.md) · [跨组边](cross-forest.md) · [Lean 入口](Lean/Study.lean) · [声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv)

在大块的跨组边取等、控制位属于外侧 BC、有向面表给定的条件下，固定一份实现和一种外部双色分组。取控制分量内一点 $u$，它的一条有向外邻边 $ad$ 在 $u$ 周围的净次数为 $n\ne0$。现在允许分量有任意多个点。

1. **其他所有控制点，合起来向同一对外部连通块贡献 $-n$。** 其中至少有一个控制点 $z\ne u$ 和一条实际外邻边 $be$，净次数与 $n$ 反号。见 [`other_flux`](Lean/ThirteenBoundaryRead.lean#L73)、[`get_counter`](Lean/ThirteenBoundaryExact.lean#L51)。
2. **若有两个不同的候选回应中心，三个中心中有一点截断其余两点在分量内的所有路径。** 见 [`distinct_counters`](Lean/ThirteenBoundaryResult.lean#L55)。特别地，若两者都与 $u$ 相邻，截断点就是 $u$，见 [`star_pair`](Lean/ThirteenBoundaryResult.lean#L64)。
3. **若删去分量的任意一点，其余点仍相互连通，则另一组三点 $z,b,e$ 唯一，净次数恰为 $-n$。** 见 [`exact_counter`](Lean/ThirteenBoundaryExact.lean#L80)。这里没有面数限制，也不要求不同入口的根路径互不交叠。

同一组三点的唯一性在固定分组后陈述。对每份实现和两种分组都能分别应用。不能把这个量词换成“一组三点同时适用于所有分组”。

## 一　先保留哪一条边来自哪个中心

用 $J$ 表示选中的自由 BC 分量。给定它的任意一部分 $M$，对每个有向面作循环换位，若恰有一点在 $J$ 里且该点属于 $M$，记下从它看去的有向对边。全部出现构成表 $E_M$，见 [`belt`](Lean/ThirteenBoundaryTable.lean#L34) 与 [`mem_belt`](Lean/ThirteenBoundaryTable.lean#L44)。两个内点共面的情况暂不进这张表。这里按出现次数计，允许同一物理点重复。

对顶点集 $X,Y$，记

$$
F_M(X,Y)=\#\{i\to j\in E_M:i\in X,\ j\in Y\}-
         \#\{i\to j\in E_M:i\in Y,\ j\in X\}.
$$

若只用 $M=\{u\}$，且 $a,d$ 在 $J$ 外，单对端点的净次数正是前篇的 $\Phi_u(a,d)$，见 [`point_flow`](Lean/ThirteenBoundaryPoint.lean#L35)。

## 二　两种外部分组各自守恒

在删轮心图上暂时补一条 $ps$ 边，用于辨认外部连通块。这个图仍然平面。先把 $J$ 的所有点移出可用路径，再按下表二分，在各侧取连通分量。下文的 $X,Y$ 是任意两个这样的分量。新边不写入有向面表。

| 分组 | 含 A 的一侧 | 含 D 的一侧 | 五圈上的抵消 |
|---|---|---|---|
| 一 | AB | DC | $p,q,r$ 同块，$s,t$ 同块 |
| 二 | AC | DB | $p,r,s$ 经辅助边同块，$q,t$ 不必同块 |

见 [`axis_read`](Lean/ThirteenBoundaryAxis.lean#L59)、[`rooted_axis`](Lean/ThirteenBoundaryBanks.lean#L49)、[`bank`](Lean/ThirteenBoundaryBanks.lean#L77)。任取一对块，给外部有向边赋权

$$
W(i,j)=[i\in X,\ j\in Y]-[i\in Y,\ j\in X].
$$

一张纯外部三角面上，至少两个顶点在二分的同一侧。它们相邻，所以在同一块。用其中任何一个同第三点记账，权值相同。三边和为零。**这个论证只用局部相邻关系，根路径的走法可以不同。** 见 [`binary_flat`](Lean/ThirteenBoundaryFlat.lean#L49) 和 [`pair_flat`](Lean/ThirteenBoundaryRegion.lean#L64)。

触及 $J$ 的边暂赋零。含两个或三个内点的三角面贡献为零，恰有一个内点的三角面则只留下对边。把全表相加，内部边正反相消，得到五圈边界的总和。表中第一种分组，边界只有一出一入。第二种分组，经过 $q$ 和经过 $t$ 的两次往返各自抵消。所以

$$
\boxed{F_M(X,Y)+F_{J\setminus M}(X,Y)=0.}
$$

这个等式对任意控制点子集都成立，见 [`belt_border`](Lean/ThirteenBoundaryBorder.lean#L64)、[`rim_three`](Lean/ThirteenBoundaryFlat.lean#L68)、[`rim_split`](Lean/ThirteenBoundaryFlat.lean#L79) 与 [`outer_balance`](Lean/ThirteenBoundaryBanks.lean#L81)。到这一步，还没有用跨组边数取等。

## 三　怎样把一个连通块读成一个物理邻点

这里使用[大块的四层取等](cross-forest.md)。固定 $u\in J$，设 $a,b$ 都是它的外部邻点。则二者初色都在 AD 中。若同在一个外部连通块，它们实际同色，记为 $L$。

沿该块从 $a$ 到 $b$ 有一条路，使用 $L$ 和 B、C 中的一个色 $K$。如果 $u$ 的颜色恰为 $K$，路加上 $au,ub$ 就在同一双色层中给出绕过 $u$ 的替代路。若不是，把控制位翻一次，沿路的全部外部点保持原色，$u$ 改为 $K$，同样出现替代路。跨组边取等保证每一行都禁止这种替代，因此 $a=b$。

这就是 [`retarget`](Lean/ThirteenBoundaryShift.lean#L49)、[`bank_unique`](Lean/ThirteenBoundaryUnique.lean#L49)。注意这里只把 $J$ 当作整体翻动了一次，没有擅自只换其中一个点。

现在取实际外邻边 $ad$，给它两端所在的外部块命名为 $X,Y$。对于同一个中心 $u$，$X$ 里的邻点只能是 $a$，$Y$ 里的只能是 $d$。故

$$
F_{\{u\}}(X,Y)=\Phi_u(a,d),
\qquad
F_{J\setminus\{u\}}(X,Y)=-\Phi_u(a,d).
$$

见 [`point_flux`](Lean/ThirteenBoundaryRead.lean#L58)。若右边为负，先在合计中选到一条净量为负的物理边，再从所有贡献这条边的中心中选到一个净量为负的中心。反号时交换读边方向。见 [`split_belt`](Lean/ThirteenBoundarySplit.lean#L35)、[`pick_point`](Lean/ThirteenBoundarySplit.lean#L56) 和 [`pick_outer`](Lean/ThirteenBoundaryReply.lean#L56)。

## 四　三个中心为什么必有一个截断另外两个

先把回应候选写宽一些。只要求 $z\in J$ 且 $z\ne u$，有实际邻点 $b\in X,e\in Y$，**暂不要求 $be$ 是边**。见 [`counter`](Lean/ThirteenBoundaryCounter.lean#L49)。第三节保证每个中心在 $X,Y$ 中各至多有一个邻点。

若 $u,z,w$ 同时接到 $X,Y$，取 $X$ 内从 $a$ 到这三处接点的路，收成一点。在 $Y$ 内从 $d$ 同样做一次。两块互不相交，同一块里的接线可以合并、复用。收缩保留 $ad$，也保留所有分量内的路。于是 $u,z,w$ 成为同一条边的三个公共邻点。

假设三个中心中任意两个都能绕开第三个，在 $J$ 内相通。这三条路全部避开收缩的两个点。如果外部有一块能同时接到三个公共邻点，就得到 $K_{3,3}$ 子式。否则三条路可以各自取出连接所需两点的互不交叠部分，收缩后得到 $K_5$ 子式。两者均违反平面性。

收缩见 [`pack_arms`](Lean/ThirteenBoundaryPack.lean#L28)、[`outside_arm`](Lean/ThirteenBoundaryPack.lean#L41)，整体结论见 [`three_links`](Lean/ThirteenBoundaryThree.lean#L31)、[`reach_order`](Lean/ThirteenBoundaryOrder.lean#L69)。被禁止的是三种绕开关系同时成立，不要求三条路事先选成互不交叠。

## 五　从分隔到逐值反号

若删去任一控制点后其余点仍连通，即 [`unbroken`](Lean/ThirteenBoundaryGate.lean#L50)，第四节排除了任何第三个候选中心。第三节给出了一个真实回应。因此 $F_{J\setminus\{u\}}(X,Y)$ 全部由这一个中心和它唯一的一对邻点承担。用 [`far_value`](Lean/ThirteenBoundaryFar.lean#L58) 和 [`same_counter`](Lean/ThirteenBoundaryCounter.lean#L67) 得到

$$
\Phi_z(b,e)=-\Phi_u(a,d).
$$

只要这一对外部块不再接到第三个控制点，同样的等式也适用。这是一个局部充分条件。交换两侧时，外部连通块不变，候选关系可反用，见 [`counter.reverse`](Lean/ThirteenBoundaryResult.lean#L51)。

[单边证明](single-edge.md)还要求第一帧和第七帧的路径所选的对应点同步。本篇只确定固定分组下的位置与净次数。多个候选中心被断点分隔时，合计反号本身也尚未给出一条单独的等量反边。一般三块分支与一般四色证明仍然开放。

本篇使用面表求和、路径归纳和禁子式分离，不调用平面图分类表。进入 `four-color/Lean` 运行 `python -B verify.py --replay` 可复核。
