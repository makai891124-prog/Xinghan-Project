# 第四份实现能否补上，取决于原图里的两种接触

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [一同换向](mixed-axes.md) · [十六格互动表](contact-grid.html) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

给定同层同组的三份实现 $f,g,h$，满足

$$
L(f)=L(g),\qquad R(f)=R(h).
$$

从 $f$ 到 $g$ 只能改变 $A,C$，从 $f$ 到 $h$ 只能改变 $A,D$。记实际发生变化的点集为 $P,Q$。现在要找第四份实现 $u$，使得

$$
R(u)=R(g),\qquad L(u)=L(h).
$$

**充要条件**是 $P,Q$ 没有共同点，且原图没有从 $P$ 连到 $Q$ 的边。见 [`iff_fill`](Lean/FourteenGateContactResult.lean#L102) 和 [`iff_sample`](Lean/FourteenGateContactResult.lean#L118)。只要能填入，它就是唯一的。这里无需假设无出口。两批改动都可以由许多个分量组成。

## 必要性有两种现场证据

第一种出现在同一点。若 $x$ 同时属于 $P,Q$，原色只能是 $A$，第一份改动令其取 $C$，第二份令其取 $D$。第四份须在同一点同时答出 $C,D$，见 [`meet`](Lean/FourteenGateContactTouch.lean#L73)。

第二种出现在同一条边。先假设没有共同点。取 $x\in P,y\in Q$ 且 $x\sim y$。如果 $x$ 原来是 $A$，$y$ 在原实现里就不能是 $A$，在 $h$ 里却要变成 $A$，而 $x$ 在 $h$ 里保持不动。这与 $h$ 本身合法矛盾。另一端同理。故这条边只能有如下读数，见 [`crossing`](Lean/FourteenGateContactTouch.lean#L110)。

|实现|$x$|$y$|
|---|---|---|
|$f$|$C$|$D$|
|$g$|$A$|$D$|
|$h$|$C$|$A$|
|要求的 $u$|$A$|$A$|

最后一行由两种投影同时确定，见 [`stored`](Lean/FourteenGateContactTouch.lean#L95)。该边两端撞色。如果已有共点，还可能同时出现接边的冲突。

## 充分性给出实际操作

两个接触都没有，就把 $g$ 限制在 $P$ 上，其余点照 $h$ 读取。各点满足两种投影，每条边都有原来的合法着色作证。外圈和五个第三点在同一组中本来逐点固定，见 [`third`](Lean/FourteenGateContactResult.lean#L110)。所以拼回的是同组实现。

这一步解决的是“给定三份，补出第四份”。若改了第一批方向以后，第二批的分量重新接通或者分裂，可能出现从未列在原表里的选项。接下来要把[新产生的分支](branch-total.md)也数进去。

[共边两侧的坐标](moving-origin.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
