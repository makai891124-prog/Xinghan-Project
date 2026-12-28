# 同一份染色，三个二分各自最少

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [两份读数](two-readings.md) · [单个投影的最小性](trim-marks.md) · [空位主文](empty-place.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

前面把三个点和空位放在一起。现在回到**删去中心的同一张三角面盘**。对面表的每条内边 $xy$，记两侧第三点为 $z,w$。若它们颜色不同，就记一次。也等价于两张面的空位不同。每条内边只数一次，令总数为 $C(g)$。

## 一　用三种方法把四个名字分成两对

把每种颜色写成两位 $(u,v)$。三个读数取 $u$、$v$、$u\oplus v$。各自在四个名字中分出两对。由于 $x,y$ 异色，在这三种读法下恰有一次给出相同的值。任一读法的[标记](mark-lift.md)是“共边两端读数相同，两侧第三点颜色不同”。

所以每条计数的内边恰好归一个投影。逐边与全图分别为 [`partition`](Lean/FourteenThreeMasksPartition.lean#L53)、[`count`](Lean/FourteenThreeMasksPartition.lean#L69)。

$$
 C(g)=|T_1(g)|+|T_2(g)|+|T_3(g)|.
$$

## 二　固定首位，什么会变

设整张图每个点的首位 $\mu$ 已给定。

- 若 $\mu_x=\mu_y$，这条内边若有贡献就只归第一种。
- 若 $\mu_x\ne\mu_y$，$z,w$ 都和 $x,y$ 相邻。各自的首位总与两个端点中的一个相同，在那一对里面只能用另一个颜色。所以 $g_z=g_w$ 当且仅当 $\mu_z=\mu_w$。见 [`determined`](Lean/FourteenThreeMasksSplit.lean#L75)。

因而

$$
 C(g)=|T_1(g)|+
 \sum_{xy\ {\rm 内边}}[\mu_x\ne\mu_y][\mu_z\ne\mu_w].
$$

等式右侧的第二项完全由首位决定。它也是另外两个投影的标记数之和。它们各自管哪些边可以有变化，合计严格保持。见 [`split`](Lean/FourteenThreeMasksSplit.lean#L118)、[`invariant`](Lean/FourteenThreeMasksResult.lean#L42)。

## 三　不必为三次最小化分别更换实现

已有一份删点图合法着色时，在**所有**删点图合法着色中选 $C$ 最小者。此处没有锁定五圈的具体颜色，也没有要求已能补回中心。

若第一种读法还可减少标记，按[精确还原](mark-lift.md)，存在一份首位相同而标记更少的合法着色。由第二节，$C$ 也会严格下降，矛盾。任意全局颜色置换都保留 $C$，因此同一次选择让三个读法分别在**保持各自逐点读数**的范围内最小。见 [`minimal`](Lean/FourteenThreeMasksOptimal.lean#L42)、[`all`](Lean/FourteenThreeMasksOptimal.lean#L55)、[`three`](Lean/FourteenThreeMasksResult.lean#L56)。

这还给出三个同时成立的[半数界与连通性](trim-marks.md)。每个投影中，只穿过同位边的面区内界上，标记至多占一半。只跨没有该投影标记的边，仍能连通整张面表。固定某一首位改到同样少的另一份实现，新实现仍全局最小，见 [`tie`](Lean/FourteenThreeMasksResult.lean#L48)。

三个最小值的比较范围不同。这没有证明可以把独立挑选的三套最少标记随意拼起来，也没有证明一份全局最小的着色一定给五圈留下可用的第四个名字。与[无冲突报告](pin-paths.md)一样，存在性还要单独处理。

[三种投影的系数](kernel-probes.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
