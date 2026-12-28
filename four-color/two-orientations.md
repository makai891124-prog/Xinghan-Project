# 保持五位读数时，双色交换跨不过这两行

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [三点联合表](three-readings.md) · [五位是怎样定义的](five-phases.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

固定同一层、同一张图、同一圈读数和同一个五位组。上节的两行之间，三个位置都要变，而且变动前的颜色包括 $A,C,D$ 三种。

**任意有限次双色交换，只要每一步仍在这一组中，就不能从一行走到另一行。** 这个结论允许每一步使用不同的两种颜色，允许交换范围重叠，也允许同时交换若干个分量。

## 一　先放宽允许的操作

把所有完整实现作为顶点。由 $f$ 到 $g$，只要求存在两色 $a,b$，使得

$$
\forall u,\qquad f(u)\ne g(u)\ \Longrightarrow\ f(u)\in\{a,b\}.
$$

终点仍是同一组中的合法实现。一次通常的双色分量交换是这样的操作。上式只约束旧的颜色，因此这里用有向可达性来表述结论。

若三个点中有一个不动，两行的结构已经决定整行不动。若三个点都动，三种旧色不能同时落入二元集合。见 [`from_one`](Lean/FourteenDiamondReadLock.lean#L81)、[`rigidity`](Lean/FourteenDiamondReadLock.lean#L88)、[`two_colors`](Lean/FourteenDiamondReadLock.lean#L98)。对有限步数作归纳得到 [`locked`](Lean/FourteenDiamondReadLock.lean#L110)。因为两行都实际出现，存在不可达的一对实现，见 [`separated`](Lean/FourteenDiamondReadResult.lean#L83)。

## 二　这里的两个集合有多大

用 $x=C$ 与 $x=D$ 分组，各占恰好一半。每一组都是若干个双色交换连通分量的并。两半各自是否连通尚不清楚。若恰有两份实现，在此层每一份都是单独的一个分量。

## 三　为什么必须带着条件读

在[十六点盘](split-example.md)上，点 15 和点 10、11 的中间层确实只出现这两行。离开指定五位组，却能通过别的交换找到出口。保持整张图、保持外圈、保持五个第三点的颜色，是逐步加强的三个条件。上面的不可达性不能单独推出整张图没有出口。

反过来，若能在某层证明这个较宽的操作关系让所有实现互达，就能排除那一层出现这种三角面。与[五圈的有向计数](same-turn.md)合起来，可以得到[五个层位同时受限](joint-layers.md)。

[两份完整着色之间的改动方向](splice-arrows.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
