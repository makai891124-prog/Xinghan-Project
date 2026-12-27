# 六条边恰好够用时，余量沿哪条路走？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [顶点周围的连接](active-links.md) · [六圈的两种配对](two-options.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

**若有改配，余边或余边端点至多六个，就必定出现一条无重复顶点的有向六圈，全部非零净量都在这一圈上。** 六圈的次序可以一次选定，在所有实现与两种分组中保持不变。

沿用[前篇](active-links.md)的条件和记号。$C(x,y)$ 是中心在 $J$、另两角在外的面，对有向边 $xy$ 贡献的净次数。每条余边只有一个方向的 $C$ 为 $+1$，以下只按这个正方向写。在空间上走六条边，与在时间上读取十个时刻是两个操作。这里证明前者的回返。

## 一　排除分叉

若只给了六条无向余边的上界，先把边定向，再记它的起点。每个余边端点必有流出，所以这张起点表覆盖全部端点。见 [`outgoing`](Lean/ThirteenHexagonSource.lean#L56) 和 [`few.small_bound`](Lean/ThirteenHexagonFew.lean#L35)。前篇的下界遂使总端点数恰为六，每一行都恰有三个 A 和三个 D。

在一点 $x$，若有两条正向边流出，就必须有两个不同的邻点向它流入。Lean 中先把已知的两条流出和一条流入的全部正反出现删去。余表在 $x$ 仍缺一次流入，故第二个流入点存在且同前三点不同。见 [`except_net`](Lean/ThirteenHexagonSource.lean#L33)、[`second_in`](Lean/ThirteenHexagonUnit.lean#L41)。这需要四个异色邻点，与异色只有三点矛盾。反向也一样。见 [`thin.unique`](Lean/ThirteenHexagonThin.lean#L35)、[`thin.unique_in`](Lean/ThirteenHexagonThin.lean#L62)、[`six.thin`](Lean/ThirteenHexagonSix.lean#L59)。结论是每个点恰有一个正向后继和一个前驱。

## 二　六步首次回到起点

从任意正向边出发，沿后继走。每步换色，不能奇数步闭合。两步闭合会使同一条实边的两个方向都为正。若四步已经闭合，另取与起点同色的第三点。它的前驱与后继都不能占用这个四圈中的异色点，因为圈上各点已有唯一的出入。异色点只剩一个，无法承担两个不同的位置。见 [`six.no_square`](Lean/ThirteenHexagonSquare.lean#L31)。

走到第六步，同色位置总共只有三个。不能回到第二步或第四步的位置，只能回到起点。见 [`six.six_steps`](Lean/ThirteenHexagonSteps.lean#L35)。所得六点互异，覆盖全部端点。唯一后继又排除了额外的非零弦。[`ring.table`](Lean/ThirteenHexagonOrder.lean#L55) 给出了双向等价，原图上的结论是 [`moves.ring`](Lean/ThirteenHexagonCurrent.lean#L77)。此结论不禁止净量为零的实边。

## 三　投到外部连通块时发生什么

固定一份初始实现和一种分组，写 $a\sim b$ 表示两点不经过 $J$ 在同一双色层内相通，允许临时边 $ps$。

**以下两条对任意圈长都成立。**

- 若 $a\to b$ 为正向余边，则有另一条正向余边 $y\to x$，满足 $a\sim x$ 和 $b\sim y$。先把 $a\to b$ 还原为实际面，取它的搭档。如果搭档在对边背面还有一个 $J$ 中心，背面就是搭档的唯一回应，于是原面也被抵消，与正向余边矛盾。见 [`current.face`](Lean/ThirteenHexagonFace.lean#L52)、[`mates.shared`](Lean/ThirteenHexagonFace.lean#L59)、[`current.partner`](Lean/ThirteenHexagonFace.lean#L76)。
- 若 $a\to b$ 和 $d\to e$ 都为正向余边，且 $a\sim d,b\sim e$，则 $a=d,b=e$。因为第一条的逆向回应也能回应第二条，反过来用唯一性即可。重合中心的可能性由同一中心在一块里最多有一个邻点排除。见 [`current.realizes`](Lean/ThirteenHexagonSingle.lean#L52)、[`current.single`](Lean/ThirteenHexagonSingle.lean#L70)。

所以块与块之间，一旦有一个正向单位，就有一个反向单位，各自唯一。这个结论保持了整数方向，即使连接两点时多次用到同一段根路径也不受影响。

## 四　六圈的局部等价式

顺着正向将六点记作 $a,b,c,d,e,f$。对于每一份初始实现和两种分组，都有

$$
\boxed{a\sim c\ \Longleftrightarrow\ b\not\sim d\ \land\ f\not\sim b}.
$$

若 $a\sim c$ 又有 $b\sim d$，那么 $a\to b$ 与 $c\to d$ 就占用同一个有向块对。若 $f\sim b$，则 $f\to a$ 与 $b\to c$ 占用同一个有向块对。两种都不可能。

反过来，考虑 $a\to b$ 的逆向回应。它必须从与 $b$ 同色的点出发，取值仅可能是 $b,d,f$。排除后两个，剩下 $b\to c$，故 $a\sim c$。见 [`paired.neighbor_pair`](Lean/ThirteenHexagonPair.lean#L50)、[`ring_rule`](Lean/ThirteenHexagonRule.lean#L63)。六圈没有指定起点，等价式可逐点旋转使用。实际接入见 [`three_ring`](Lean/ThirteenHexagonResult.lean#L74)。

[下一篇](two-options.md)将同一批六点在不同行中的这些等价式连起来。这里没有从任何图分类表中读取六圈，圈长与次序均从整数流推出。一般四色证明仍未完成。
