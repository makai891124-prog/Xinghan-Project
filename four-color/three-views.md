# 换一次起读点，大块里的一行会去哪里？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [五轮归约](real-reduction.md) · [十四步](fourteen-clock.md) · [连续三席](three-seats.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

**若某种 AD／BC 分组恰占同边界合法实现的一半，其中每一行换一步后，都独占新起点的一个分组。** 见 [`next_unique`](Lean/ThirteenRelayHalf.lean#L31)。本篇用它证明，每三次连续起读中至少一次有四种分组。后文将用一条整数边权把“三次”缩为[两次](three-seats.md)。

以下固定一张平面五轮、删中心图、有限支撑与标准色名。边界是 $A,B,A,C,D$。同一起点的一行是对整张删中心图的合法着色，五圈及支撑外的颜色已固定。按第一位分成 AD 与 BC。所谓一种分组是**整张图**的第一位函数，不是单个点上有几种颜色。假设没有双重复用。在引用三块结论时另有一张有向三角面表和三角形生成闭走条件，详见 [`narrow`](Lean/ThirteenRelayResult.lean#L33)。

## 一　什么随观察位置而动

起点依次经过 $p,s,q,t,r,p$。每一步以当前的 $p$ 为根，重算 AC 分量，在该分量中交换 A、C。再对所有点做同一个色名置换，将新起点的边界写回标准形式。若置换前是二位 $(a,b)$，置换后为 $(a\mathbin\oplus b,\neg b)$。此式作用在交换后的颜色上。见 [`step`](Lean/ThirteenRelayStep.lean#L38)、[`step_inj`](Lean/ThirteenRelayStep.lean#L41)、[`next_panel`](Lean/ThirteenRelayStep.lean#L47)。

AC 交换对异或没有影响。以 $M_i,B_i,C_i,D_i$ 分别记第 $i$ 步的第一位及各色点集，逐点有

$$
M_{i+1}=a_i\mathbin\oplus b_i,\qquad
B_{i+1}=D_i,\qquad C_{i+1}=B_i,\qquad C_{i+2}=D_i .
$$

这里的 $M_i$ 是布尔函数，集合等式则约定读作逐点判定相同。证明见 [`one_record`](Lean/ThirteenRelayBit.lean#L34)、[`two_records`](Lean/ThirteenRelayBit.lean#L56)。式中两边始终在**同一物理点**上取值。若只知道两处读数的总数相等，就不能这样传递。

## 二　恰占一半为什么会在下一步分散

旧分组固定后，下一步的第一位把旧 AC 与 BD 分开。由[半数块的接根性质](cross-forest.md)，每一行的每个 AC、BD 分量都接到五圈。同层的旧边在下一步仍是同一第一位的边，故每个新点都有同第一位的路接到五圈。见 [`to_reach`](Lean/ThirteenRelayUnique.lean#L53)。

若另有一份实现与新行的第一位相同，沿上述路，相邻两点的第二位只能互反。两行的第二位是否相异也就沿路不变。五圈处两行相同，所以全路相同。支撑外由背景固定。见 [`rooted_unique`](Lean/ThirteenRelayUnique.lean#L31)。再结合单射可知，不同出发行必占不同的新分组。

## 三　只剩三种分组时的两行

[两块定理](two-halvings.md)排除了少于三种的情形。若又没有第四种，就恰有三块，大小为 $2:1:1$。由[十五步排除](fifteen.md)及三块控制位结论，大块有一个自由 BC 分量。只翻这个分量得到两行 $d,e$。它们起点的 D 点集相同，C 点集不同，走一步后各自独占分组。见 [`choose_two`](Lean/ThirteenRelayPair.lean#L39)、[`make_relay`](Lean/ThirteenRelayRelay.lean#L43)。

现在固定在同一个起读位置。若另有两行各自独占分组，它们都不能落在大块，而且不能互相同组。因此两个小块都只含一行。按比例，大块恰有两行，正是 $d,e$。这说明除给定的两份单行以外，所有行都在 $\{d,e\}$ 中。见 [`double_at.occupied`](Lean/ThirteenRelayRemain.lean#L38)、[`double_at.exact`](Lean/ThirteenRelayRemain.lean#L49)。这条结论以两份独占分组的行已经存在为前提。

假设连续三处都只有三种分组，每处都选出上述一对。

1. 第一对走一步后，不能是第二对中的任何一行。
2. 用单射再走一步。第一对的两步像仍不同，且都避开了第二对的一步像。
3. 第二对的一步像恰是末处两份独占分组的行。第一对的两步像只好占满第三对。

第一对有同一个 D 点集，故两步后有同一个 C 点集。第三对的 C 点集却不同。这就是 [`three_impossible`](Lean/ThirteenRelayBad.lean#L53) 和 [`one_in_three`](Lean/ThirteenRelayResult.lean#L52)。

## 四　背景能否制造假的第四种分组

固定任意参考行，支撑内照抄候选行，支撑外用参考背景。所有实边的两端都在支撑内。原来的候选行本来就在支撑外相同，所以四种分组间的差异都保留。若给定参考行落在这四种之外，也可以任取其中三种补齐它。见 [`copy_ne`](Lean/ThirteenViewsCopy.lean#L48)、[`group4.transfer`](Lean/ThirteenViewsCopy.lean#L71)、[`four_fix`](Lean/ThirteenViewsChange.lean#L44)。

在[五轮场景](real-reduction.md)中，每个支撑点都能在面表中找到。[`show_all`](Lean/ThirteenViewsSites.lean#L34) 把四行的六对差异全部落实到表内的非五圈点。六次见证可以复用顶点。[`read_adjacent`](Lean/ThirteenViewsResult.lean#L38) 再给出物理五圈上相邻两席都有这个性质。下一步要分清行的数量、分组的数量以及[同一行在不同时间的回返](two-windows.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
