# 单份实现十步不复原，整组读数怎样复原

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [五位联合读数](five-phases.md) · [多数规则](strict-majority.md) · [操作十层表](ten-grids.html) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

此前的[十时刻整数环绕](ten-lift.md)需要在特定读数上接合两端。现在把观测对象扩大到一整组着色。我们可以在**不预设 BC 分组数，也不要求任何一份实现十步复原**的情况下再用一次这个整数结构。

先给出结果。固定五个外沿第三点，任选能实现的一份五位读数。若整盘没有出口，这一组至少有两份完整着色。把它们在十个起读位置下分别按颜色计数，每个顶点有四十个整数。必有一层、一个外圈和第三点之外的点，四种颜色的占比全都不过半。若这组实现数为奇数，该处至少有三色出现。见[内层分歧](inner-choice.md)。

## 一　固定什么，允许什么变化

盘是从平面五轮删去中心 $v$ 得到的图，保留定向三角面表。设外圈为 $Y$，第三点为 $Z$，起始五位为 $\rho$，该组的实现数为 $N>0$。相对颜色按 $A=00,B=11,C=01,D=10$ 编码。第 0 层的五圈读作 $A,B,A,C,D$。

层号 $i$ 模十。第 $i$ 层从物理位置 $3i\bmod5$ 起读，$Y,Z$ 一起挪动。五位也照这个次序重排，奇数层再同时反转。这是沿[五位交接](five-phases.md)的反向编号，以便与原先十时刻的 D、B、C 顺序一致。第 $i+1$ 层往前挪两席，恰好得到第 $i$ 层。见 [`step`](Lean/FourteenTenSlicesFrame.lean#L68)、[`signStep`](Lean/FourteenTenSlicesFrame.lean#L72)。

对**同一个原顶点** $x$ 记录

$$
M_i(x,c)=\#\{\text{第 }i\text{ 层、在 }x\text{ 读到 }c\text{ 的完整实现}\}.
$$

没有把每个点的可能颜色自由拼装。定义逐份取自全图，见 [`occurs`](Lean/FourteenPulseMassCount.lean#L80)。十层各自的实现数都是 $N$，见 [`once`](Lean/FourteenPulseMassCarry.lean#L42)、[`uniform`](Lean/FourteenTenSlicesCounts.lean#L65)。十层在计数上首尾相接，即便一份起点十步后换成了同组另一份实现也无妨。

## 二　只带走几条必要的关系

对任意一层、顶点和实边 $x\sim y$，有

$$
M_i(x,c)\ge0,\qquad \sum_c M_i(x,c)=N,\qquad M_i(x,c)+M_i(y,c)\le N .
$$

最后一条是同一批实现中两个互斥事件的计数。沿时间另有

$$
M_i(x,D)=M_{i+1}(x,B),\qquad M_i(x,B)=M_{i+1}(x,C).
$$

证明要点是同一份报告 $q$ 在两层中共用。它读 1 时，前后两份外侧报告互反。先得到一个方向的事件注入，再对事件的补集做同样的事。总数相同，于是事件数逐项相等。见 [`exclusive`](Lean/FourteenPulseMassEdges.lean#L58)、[`carry`](Lean/FourteenPulseMassCarry.lean#L75)、[`links`](Lean/FourteenPulseMassResult.lean#L42)、[`pass`](Lean/FourteenTenSlicesCounts.lean#L75)。

五圈上何时读到 D 已经确定。全部条件汇入 [`assemble`](Lean/FourteenTenSlicesResult.lean#L46)。只保留这张表，会失去同一层不同点之间的大量联合信息。我们先用保留下来的量做[严格多数试验](strict-majority.md)，再用[一张有出口的盘](split-example.md)检查损失的代价。

这里的升维是增加可同时核对的读数。支撑图始终是同一张平面图。十乘四是坐标数，这些坐标有约束，不是四十个独立自由度。

[对半事件与时间环绕](equal-events.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
