# 一条穿面路为什么不能绕过任何一条跨根边

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [标价场主文](frame-fields.md) · [有向面积](signed-area.md) · [此前的十二项](twelve-defect.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

前几篇允许两份着色各自变化。现在固定**同一张图、同一份内部实现、两个指定的连通分量**。这里有两种路，第一种从一条边经相邻三角面走到另一条边，第二种沿图上的边从顶点走到顶点。先保持区分，最后看它们怎样相互限定。

## 一　取回两个根，暂时忘掉其余分量

删掉中心，按五圈 $P,Q,R,S,T$ 取项目中的一份标准实现，颜色为 $A,B,A,C,D$。假定全图没有双复用出口，允许在检验这个假设时变更整份实现。取

* 只沿 $A,C$ 两色从 $R$ 能到达的分量 $X$。
* 只沿 $B,D$ 两色从 $Q$ 能到达的分量 $Z$。

$S$ 直接与 $R$ 相邻。$T$ 必属于 $Z$，否则已有换色出口。$P$ 虽然也读到 $A$，却不能属于 $X$，否则会触发项目中两条异色链的碰撞判据。见 [`four_inside`](Lean/FourteenRootAxisRoots.lean#L85)。**相同颜色可以属于不同的根。**

保留三个点全在 $X\cup Z$ 内的面。对两个端点都保留的边，取原三方向数 $d$ 的 $(1-d)\bmod3$，其余边全给 $2$。这样得到 $U$。

| $U$ | 边的身份 |
| --- | --- |
| 0 | $X,Z$ 之间的 $AB$ 或 $CD$ |
| 1 | $X,Z$ 之间的 $AD$ 或 $BC$ |
| 2 | 同根边，以及至少有一端未保留的边 |

一张面若只有两个点保留，它们之间的方向在原表中必须为 $2$。否则第三点会沿 $AC$ 或 $BD$ 直接加入其中一根。于是空面三边都取 $2$。互补簇可以把保留边标成 $2$，其余沿用原方向。两张表都合法。见 [`edge_two`](Lean/FourteenRootAxisSplit.lean#L58) 与 [`selection`](Lean/FourteenRootAxisSelection.lean#L47)。

为对齐[两路交会的记号](edge-directions.md)，从 **$T$** 开始读 $TP,PQ,QR,RS,ST$，恰得 $2,2,0,2,0$。互补簇在外圈有非零读数，方向 $1$ 的边两侧也确实没有空面。见 [`root_data`](Lean/FourteenRootAxisOuter.lean#L66)。

## 二　同一条内边，两个真正的第三点

应用[有向面积等式](signed-area.md)，得到一条内边 $xy$，在两个穿面范围内都能到达。其两侧为 $(x,y,z),(y,x,w)$。四个点都属于 $X\cup Z$，$xy$ 是 $AD$ 或 $BC$，两个端点共享第一位。两侧原表符号相同，因此第三点不能同色。**$x,y,z,w$ 四个颜色各异。** 见 [`root_diamond`](Lean/FourteenRootAxisResult.lean#L77)。这里只保证两张三角面，没有添上 $zw$ 这条边。

## 三　从可能有很多条路，到每一条必经的边

从 $QR$ 出发，只经过 $U=0,1$ 的边穿面走到 $ST$。这条路存在。更强的是，对实际边，属于两根之间恰等价于处在从 $QR$ 可达的这个范围里。见 [`two_cuts`](Lean/FourteenRootStripPath.lean#L51) 和 [`one_component`](Lean/FourteenRootStripPath.lean#L79)。

把允许通行的范围进一步收紧到任意无向集合 $F$，只准含跨根边。只要还能从 $QR$ 穿面走到 $ST$，就有

$$
xy\in F\quad\Longleftrightarrow\quad xy\text{ 是跨根边}\qquad(xy\text{ 为实际边}).
$$

证明只需一个整数。沿这条路[积分](edge-directions.md)得 $p$。它沿任何非 $F$ 的边保持不变。两根各自连通，所有同根边都禁行，所以 $p$ 在 $X$ 上恒为 $p(R)$，在 $Z$ 上恒为 $p(Q)$。偏偏 $p(R)-p(Q)=1$。漏掉任何一条真实的跨根边都会要求这两个数相同。见 [`must_use`](Lean/FourteenRootStripResult.lean#L67) 和 [`exact_range`](Lean/FourteenRootStripResult.lean#L88)。

可取 $F$ 为某一条路实际用过的边。此时连绕路、折返也不能省掉任何跨根边。这个结论固定了当前的根和实现。**换色以后哪些边仍然跨根**，需要另外核对。

## 四　换回沿顶点走，强迫一个方向

令 $p$ 在 $X$ 上为一，在 $Z$ 上为零。在图上只走跨根边。$AB,CD$ 允许双向走。$AD,BC$ 从 $x$ 走向 $y$ 必须有两侧真实三角面，第三点不同，且按面表方向读的两个符号相同，满足

$$
s(x,y,z)\big(p(y)-p(x)\big)=1.
$$

这里 $s$ 取自本篇变换后的 $U$。从 $Q$ 出发，按这条规则必能走到 $S$。见 [`locked_path`](Lean/FourteenDirectedResult.lean#L71) 和 [`within`](Lean/FourteenDirectedResult.lean#L79)。

证明把所有已能到达的点连同孤立于这个规则的 $P$ 标为一，其余标为零。若到不了 $S$，也到不了 $T$。这个新标记沿 $U=0$ 的边不变，和 $p$ 在外圈恰好组成上一篇的单位方形。于是必有一条从一走向零的允许边，与可达集封闭矛盾。见 [`forward`](Lean/FourteenDirectedStep.lean#L82)、[`must_reach`](Lean/FourteenDirectedCut.lean#L67) 和 [`walk`](Lean/FourteenDirectedResult.lean#L52)。

我们得到的是无出口假设下的空间约束。它与[十二项分量的排除](twelve-defect.md)可以分别检验。还需控制重新选择内部实现时这些根、方向和面怎样一起改变，才能推进一般存在性问题。

接着看[如何消去折返](strip-current.md)与[四个指定根的交叠](four-root-current.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
