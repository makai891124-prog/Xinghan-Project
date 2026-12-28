# 同一条交界读数只有一份实现，当且仅当看见的是森林

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [互补森林](complement-forest.md) · [联合上界](joined-gates.md) · [曾经需要交替点的结果](path-pair.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

在项目的五轮圆盘场景中，固定 $Y,Z$、五位组、时间层和一份具体实现 $f$。下表的每一行给出三个等价条件。$\ell,r$ 是[同入端与同出端的实现数](joined-gates.md)。中间一栏只看 $f$，右栏却在数整个组中与它相容的其他实现。

|固定的观测|在这一张图上|在全部实现中|
|---|---|---|
|$D_f,B_f$|$BD$ 诱导图是森林，等价地，每个 $AC$ 分量都能到达外圈|$\ell=1$|
|$B_f,C_f$|$BC$ 诱导图是森林，等价地，每个 $AD$ 分量都能到达外圈|$r=1$|

精确声明见 [`trees_iff`](Lean/FourteenGateExactResult.lean#L52)。这一等价**无需预设整盘无出口**，也无需十层里存在交替点。

## 一条环怎样产生第二份实现

以第一行为例。$BD$ 图中若能绕路，就有一个 $AC$ 分量接不到外圈，这是[平面对偶的结论](complement-forest.md)。还得确认换色后五位不会变。由于[第三点的许可位置](six-paths.md)中没有一种允许一个接不到外圈的 $AC$ 分量停留，它也避开了全部第三点。翻动这一整个分量，边界、五位以及各点是不是 $D$、是不是 $B$ 都不变，且至少一个点换了色。见 [`change`](Lean/FourteenGateForestTurn.lean#L55)、[`ac`](Lean/FourteenGateForestTurn.lean#L81)、[`manyL`](Lean/FourteenGateForestMany.lean#L52)。第二行用 [`ad`](Lean/FourteenGateForestTurn.lean#L85)、[`manyR`](Lean/FourteenGateForestMany.lean#L61)。

## 对照一条路上的两份报告

反过来，同一组 $D,B$ 位置以外只剩 $A,C$ 两个可能。在一个连通的 $AC$ 分量里，两份实现若在某一点相同，沿任意边都必须继续相同。两份实现在外圈本来就一致。只要每个分量都接到外圈，就没有地方能改变。见 [`detailL`](Lean/FourteenGateExactDetail.lean#L55)、[`detailR`](Lean/FourteenGateExactDetail.lean#L62)、[`along`](Lean/FourteenGateExactDetail.lean#L69) 与 [`use_root`](Lean/FourteenGateExactDetail.lean#L87)。

这也说明为何单记 $BD$ 的**顶点并集**还不够。两种颜色各自在什么位置也须保留。只知道两者并集时，上面的推理不能推出这两个颜色的方向一致。

## 再放回时间

现在加上整盘无出口的假设，调用[联合上界](joined-gates.md)。

* 同一份实现里两种诱导图只要有一个含环，就有 $N\ge4$。两种都含环，则 $N\ge5$。见 [`size`](Lean/FourteenGateExactResult.lean#L74)。
* 若 $N\le3$，这一组任何层、任何实现的 $BC$ 和 $BD$ 都是森林，见 [`both`](Lean/FourteenGateExactResult.lean#L88)。若 $N=4$，每份实现里至少有一种是森林，见 [`either`](Lean/FourteenGateExactResult.lean#L97)。

它限制了可能的绕路，也允许有很多不同的树形连接。尚不能据此认定阻挡路不存在，更不能据此断言整个圆盘已有出口。

[沿十层交换后续路径](time-splice.md) · [退回到原始的两份实现](two-samples.md)

[从唯一恢复到完整计数](free-axes.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
