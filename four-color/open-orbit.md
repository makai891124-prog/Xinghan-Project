# 为什么一对能拼的报告会逼出下一份

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [五位地址](square-loop.md) · [边界上的两种手术](weak-sides.md) · [长回返](whole-cycle.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

## 一　真实的起点

本项目的归约场景提供一份删点盘着色，外圈读成 $A,B,A,C,D$。取 $A=00,B=10,C=11,D=01$。把每个点的两位异或，作为第一份报告。再把第一位单独抄出，作为第二份。这个变换可逆，所以两份能拼，见 [`source`](Lean/FourteenLongChainStep.lean#L145)、[`read`](Lean/FourteenLongChainStep.lean#L121)。外圈分别为 $D_0=01001$、$D_2=01010$。

为了考察后面会发生什么，暂时假定整张删点盘没有任何一份着色能在五邻点上形成两对重复。以下推演用这个全称假定，**仅知道当前着色没有出口还不够**。

## 二　把眼前的一对转到同一把尺上

轮转五处编号，设当前的 $p$ 读成 $D_4=10010$，上一份 $q$ 读成 $D_2=01010$。它们能拼。沿 $p$ 值相同的边走，在任意一个完整连通分量上翻转 $q$ 都可以。因为 $p$ 相同的边两端一起翻或一起保留，$p$ 不同的边已经区分。见 [`change`](Lean/FourteenLongChainStep.lean#L129)。

若 $0,3$ 在 $p=1$ 的部分不相通，翻转含 $0$ 的一簇，$q$ 在外面变成 $11010$。拼起两份便得到

$$
11,\quad01,\quad00,\quad11,\quad00.
$$

这里已有两对重复，与假设冲突，见 [`exit`](Lean/FourteenLongChainAdvance.lean#L121)。

于是 $0,3$ 之间有一条全一的路。平面分离迫使从 $4$ 出发的全零分量碰不到 $1,2$，见 [`forced`](Lean/FourteenLongChainAdvance.lean#L139)。在这个分量上翻 $q$，再把它整份反向，外面读成 $10100=D_1$。得到后一份搭档，见 [`advance`](Lean/FourteenLongChainAdvance.lean#L147)。起点的轮换和这个操作相容，见 [`onward`](Lean/FourteenLongChainRotate.lean#L142)。

## 三　同一个位置再读一次

现在从任意能拼的 $D_0,D_2$ 起步。上面的推理迫使我们能依次补上 $D_4,D_1,D_3$，随后又能找一份 $D_0$。见 [`build`](Lean/FourteenLongChainResult.lean#L121)、[`next_start`](Lean/FourteenLongChainResult.lean#L130)。但[方格面积](square-loop.md)排除了用原来那一份 $D_0$，所以这一圈至少经历了一次实质性的内部变化，见 [`two_possible`](Lean/FourteenLongChainResult.lean#L135)。这一步允许每次在全部可用的搭档中重新挑选。

甚至还知道至少有两个[同时通到外圈的回文面](rooted-area.md)，见 [`required`](Lean/FourteenLongChainResult.lean#L145)。它们分别记录了首尾两次在同一面上怎样冲突。

仍需分清两个量词。任意走完这一圈，下一份都不同于刚才的起点。把这句话重复两次，只能排除相邻两圈之间原地不动。它允许在更久以前出现过的几份实现间循环。这个多圈问题没有在这里得到解决。

[同一对不共边的面](time-volume.md)

[五个第三点](five-phases.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
