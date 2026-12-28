# 把五圈剪开，每一道切口都读到同一个整数

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [中心簇的面和](odd-charge.md) · [十层互动表](ten-grids.html) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

现在只取一个中心 $x$，假设它的邻点全是三层邻点。将每次出现的有向三角面循环写作 $(x,y,z)$，留下有向对边 $(y,z)$。不改变原顶点，不把多次经过同一个点当成多个独立的时刻选择。

给定 $x$ 的一个 $AB$ 时刻 $i$。朝向时间五圈的减二方向越过 $i$ 与 $i-2$ 之间的切口，记 $+1$。反向记 $-1$。其余记零。具体记为

$$
J_i(y,z)=[t_y=i,\ t_z=i-2]-[t_z=i,\ t_y=i-2] .
$$

方括号是条件成立时取一、否则取零的指示数。**对每一个这样的 $i$，所有对边的 $J_i$ 之和都恰为[上一节](odd-charge.md)的 $k$。** 各个切口的正反往返总数仍可不同。

## 一　同一个势函数

令 $d_i(y)$ 为 $(t_y-i)\bmod 10$ 在 $0,2,4,6,8$ 中的代表。于是每条对边都满足

$$
2W(y,z)+3(d_i(z)-d_i(y))=30J_i(y,z).
$$

沿加二方向走一步时，$W=-3$。若不越过切口，势差为二，左边为零。越过时，势差从二变为负八，左边为负三十。反向走时三个量一齐变号。见 [`turn`](Lean/FourteenFanIndexCut.lean#L66)、[`edge_law`](Lean/FourteenFanIndexSum.lean#L72)。

## 二　为何允许路径相交和复用

把面表保留重数投到对边表。所有势差之和为零。原因是每条经过 $x$ 的内边正反出现次数相等，于是同一个邻点作为起点和终点的次数也相等。这里用的正是每次见到同一个物理点都必须读同一个 $t_y$。见 [`relate`](Lean/FourteenFanIndexLink.lean#L90)、[`sum_law`](Lean/FourteenFanIndexSum.lean#L84)、[`time_index`](Lean/FourteenFanIndexSum.lean#L97)。

于是 $30\sum J_i=2T=30k$。当 $k$ 非零时，五个切口都得有相同符号的实际经过。每次经过都能回到面表，指出一个具有所需次序的三角面。见 [`complete`](Lean/FourteenFanIndexPass.lean#L90)。

## 三　回到待补点的那张图

若整盘无出口，在一个非空五位组里取一个交替点。只要它的对边表长度为奇数，便至少有下列一种情形。

* 有邻点在某一层出现分歧，且至少有三种颜色实际出现。
* 有邻点至少在五层出现分歧。
* 对边至少五次出现。在五个相邻时隙对上，分别有一个三角面见证它们，并能同时按一个方向选取。

见 [`choice`](Lean/FourteenFanIndexResult.lean#L74)、[`fan`](Lean/FourteenFanIndexResult.lean#L83)、[`scene`](Lean/FourteenFanIndexResult.lean#L88)。前两项允许重合。第三项给出五个时隙上的存在性，未断言挑出的五张面首尾相接。若要把它们拼成一张更大的图，还得约束对边另一侧的第三点。

[把时间缺口还原为三点颜色和共同根](joint-layers.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
