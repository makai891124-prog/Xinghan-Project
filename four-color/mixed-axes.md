# 什么时候两个指数可以相加

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [独立的一簇](free-axes.md) · [分别计数](power-at-gate.md) · [直接操作](contact-grid.html) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

选 $m$ 个自由 $AC$ 分量和 $k$ 个自由 $AD$ 分量。设前一批顶点合起来为 $P$，后一批为 $Q$。这里只要求选中的分量在各自双色图里不同，不要求把所有分量选完。

若 $P$ 与 $Q$ 既不共点，彼此也没有一条实边相连，就可以把两批方向同时放入一个坐标表中。

## 先在空间上拼接

把 $P$ 外的 $AC$ 方向固定，把 $Q$ 外的 $AD$ 方向固定。更精确地说，$P$ 内只许用 $A,C$，$Q$ 内只许用 $A,D$，其他顶点读数与出发实现相同。记所有满足这些条件的同组实现为 $S$。

交换一批中的一个分量后，它不会接上另一批。假若沿新双色路第一次走出选区，下一点仍是未变的点，原图里本来就可以走这一步。这与选区由完整分量组成冲突。见 [`inside`](Lean/FourteenSeparatedFieldsZone.lean#L105)、[`separate`](Lean/FourteenSeparatedFieldsAxes.lean#L93)。因此选出来的方向在**每一次操作之后**仍可单独选择。见 [`changes`](Lean/FourteenMixedAxesChange.lean#L96)。

另一方面，两份实现只要在所选代表点上相同，就可沿原先的双色路核对选区的全部顶点，见 [`in_region`](Lean/FourteenMixedAxesRead.lean#L73)、[`faithful`](Lean/FourteenMixedAxesRead.lean#L96)。应用[一般的二值计数](free-axes.md)给出

$$
|S|=2^{m+k}.
$$

见 [`joint_width`](Lean/FourteenMixedAxesResult.lean#L70)。这里还没有动用整盘无出口。

## 再回到时间上拼接

取 $S$ 里的任意两份实现。用第一份给 $P$ 内的点着色，用第二份给其余点着色。因为没有跨越 $P,Q$ 的边，每条边都能找到一份原来的着色，同时核对两个端点。所得实现保留第一份的出端和第二份的入端。见 [`proper`](Lean/FourteenSeparatedFieldsBlend.lean#L67)、[`join`](Lean/FourteenSeparatedFieldsBlend.lean#L81)、[`rectangle`](Lean/FourteenSeparatedFieldsBlend.lean#L106)。

这恰好满足[十步接缝的条件](joined-gates.md)。在整盘无出口的假设下，$S$ 的规范十步终点不能落入 $S$，所以

$$
\boxed{2^{m+k+1}\le N.}
$$

见 [`room`](Lean/FourteenMixedAxesResult.lean#L82)。若只验证各选区内部有足够多的实现，遗漏了任意一对之间的拼接，就不能多得到这个因子二。

[接触为什么会破坏拼接](contact-test.md) · [十五点圆盘](contact-example.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
