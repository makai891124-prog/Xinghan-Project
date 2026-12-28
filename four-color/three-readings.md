# 升维时把哪一项放回来

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [同一张图，两条路一起换根](root-pair.html) · [观测与标价](valuation-atlas.md) · [三层邻点](tight-times.md) · [对边实例](fan-example.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

一个点的读数可以很精确，却仍然丢掉它和别的点怎样一起变化。这里把最小的一片邻域嵌进更大的记录空间。先让读者只看三个点各自的计数，再打开“它们来自哪一份实现”这一栏。

## 一　选择同一条真实边

在[十层表](ten-grids.md)中，取交替点 $x$ 及两个互相相邻的[三层邻点](tight-times.md) $y,z$。任选起点，按[时间五圈](fan-five.md)排定两点的先后，令 $y$ 的缺口是 $i$，$z$ 的缺口是 $i+2$。图上的面方向可以与这个次序不同。颜色沿用 $A=00,B=11,C=01,D=10$。

一个三层邻点在缺口三层里其实都有 $A$ 占一半。其余一半按层号依次为 $D,B,C$。原因是任何非 $A$ 的对半事件都要对应同一条从 $D$ 出发的三层记录，而这样的记录只能从 $i-1$ 开始。故每层只有一种非 $A$ 色能占半数，另一种半数只能给 $A$。见 [`shared`](Lean/FourteenJointSlotsPins.lean#L79)、[`single`](Lean/FourteenJointSlotsPins.lean#L89)、[`a_half`](Lean/FourteenJointSlotsPins.lean#L97)、[`before`](Lean/FourteenJointSlotsResult.lean#L100)、[`center`](Lean/FourteenJointSlotsResult.lean#L75)、[`after`](Lean/FourteenJointSlotsResult.lean#L86)。

## 二　同层的三份读数

只看中间的第 $i+1$ 层，得到下表，见 [`times`](Lean/FourteenJointSlotsResult.lean#L119)。

| 点 | 分别可见 | 各自份数 |
|---|---|---|
| $x$ | $C,D$ | 各 $N/2$ |
| $y$ | $A,C$ | 各 $N/2$ |
| $z$ | $A,D$ | 各 $N/2$ |

先把它们看成三个二选一，共有八个形式上的组合。现在要求来自同一份整图着色。若 $x=C$，则 $y$ 被迫取 $A$，随后 $z$ 被迫取 $D$。若 $x=D$，则 $z$ 被迫取 $A$，随后 $y$ 取 $C$。所以联合读数只有

$$
(x,y,z)=(C,A,D)\quad\text{或}\quad(D,C,A).
$$

这两行各出现 $N/2$ 次。见 [`together`](Lean/FourteenDiamondReadRead.lean#L113)、[`both`](Lean/FourteenDiamondReadResult.lean#L72)。分歧在三点间并不独立。把实现看作一列，完整的三点张量可写为

$$
\frac{N}{2}\bigl(e_C\otimes e_A\otimes e_D+e_D\otimes e_C\otimes e_A\bigr).
$$

这里 $e_c$ 是颜色 $c$ 对应的基向量。张量记法表达的就是逐行计数，Lean 直接验证两行的内容和中心点的对半计数。用三张边际表相乘会把六个从未出现的组合也加进来。

## 三　把对边另一侧接入

若 $w$ 同时邻接 $y,z$，它总是只能取 $B$ 或者与 $x$ 同色。若它在本组中完全确定，就只能取 $B$。见 [`other_side`](Lean/FourteenDiamondReadResult.lean#L90)、[`fixed`](Lean/FourteenDiamondReadResult.lean#L100)。并未证明每份实现都要作同一个选择。

这一步让一种颜色的变化显出它在另外两个点上必须同时完成的动作。接下来把[双色交换](two-orientations.md)、[六类根路](six-paths.md)和[时间交接](twin-roots.md)逐一接回这个局部读数。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
