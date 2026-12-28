# 要把十步接成一个圈，究竟需要恢复多少信息

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [早期的标价问题](valuation-atlas.md) · [升维的出发点](higher-view.md) · [十层表](ten-grids.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

从一维的观察者想起。只看一帧，读到的可能只是闪烁的点。要把两段观测接在一起，真正需要追问的是，**下一段究竟用到了上一段的哪些区别？** 这给“解耦”一个可检验的含义。先写下交接所用的全部信息，再看被舍去的区别能否影响交接。

## 把一张图放进更大的空间

固定[五圈、第三点、五位读数和时间层](ten-grids.md)。下文的每一份实现都是整张去心圆盘上的合法着色。全图颜色为 $A=00,B=11,C=01,D=10$。用 $D_f$ 表示在着色 $f$ 中取 $D$ 的**顶点集合**，其余类推。给每份实现两个投影

$$
L(f)=(D_f,B_f),\qquad R(f)=(B_f,C_f).
$$

若有 $n$ 个点，两边都可以看成两串长度 $n$ 的零一向量。把能同时实现的一对投影画成一条边，左端是 $L$，右端是 $R$。这样得到一个二部图。四个坐标块中两次出现的 $B$ 必须逐点相同。两个投影合起来确定 $B,C,D$，余下的点全是 $A$，故一对端点之间至多一条边。见 [`identify`](Lean/FourteenCrossGateWeight.lean#L51)、[`inject`](Lean/FourteenCrossGateWeight.lean#L57)。坐标变多了，哪些坐标必须共享也露了出来。

时间向前一步，层号从 $i$ 降到 $i-1\bmod 10$。允许把 $f$ 接到 $g$ 的精确交界条件是

$$
R(f)=L(g),\qquad B_f=D_g,\quad C_f=B_g.
$$

这是本文放宽后的轨迹规则。每层都取真实实现。规范换色一定服从它。任意满足此式的一步，未必恰是规范换色所算出的那一步。这里故意保留改道余地。见 [`script`](Lean/FourteenReturnMassFilm.lean#L75)、[`equiv`](Lean/FourteenGateTravelValue.lean#L60)。

## 恢复一端就足以造成矛盾

假如轨迹 $f_0,\ldots,f_{10}$ 首尾的入端相同，第九步的出端就可以直接接到 $f_0$。于是前十帧在同一张图上组成一个完整十时钟。把每点收到 $D$ 的时刻标出，邻接保证相容，五圈给出规定的外沿。它违反[十时刻整数环绕](ten-lift.md)。见 [`impossible`](Lean/FourteenReturnGateClose.lean#L46)、[`line`](Lean/FourteenReturnGateResult.lean#L45)、[`no_first`](Lean/FourteenReturnGateResult.lean#L56)。这个矛盾只用到适当的定向三角面表、逐帧着色、外沿 $D$ 和交接规则。

若恢复的是出端，就把切口往前移一步，两条相同出端给出两条相同入端。见 [`no_second`](Lean/FourteenReturnGateResult.lean#L73) 和 [`both`](Lean/FourteenReturnGateResult.lean#L79)。因此，对能继续的合法轨迹，

$$
L(f_0)\ne L(f_{10}),\qquad R(f_0)\ne R(f_{10}).
$$

这允许许多顶点单独复原。两处不等也可能由不同的点见证。下一步要看这种区别如何限制**全部**实现的数量。

[整类读数的上界](half-bound.md) · [两端联合起来](joined-gates.md) · [回到图上的森林](small-mass.md) · [十步中的换路](time-splice.md) · [任意改道与两半的标签](path-label.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
