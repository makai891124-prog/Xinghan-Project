# 每一处对半都能选一边吗

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [十层计数](ten-grids.md) · [时间展开](time-unfold.md) · [十五边例子](one-point-loop.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

把[同一组的所有实现](ten-grids.md)叠起来，一个位置指一个层号 $i$ 和一个原顶点 $x$。这一层有 $N$ 份着色。在每个位置上，若有一种颜色严格超过一半，就选它。若恰好两色各一半，能否在所有位置间一致地选出一色？

**若整盘无出口，每个非空五位组至少遇到下列情况之一。**

* 同一层的某个内点，四种颜色都不过半，且不能用两色对半解释。这一格至少有三种颜色分别在真实的整图着色中出现。
* 在下文的对半事件图中，有一条不重复节点的负闭路。它的净时差是十的非零倍数，穿过每一道时间切口，至少有十五条事件边。

总结果见 [`either`](Lean/FourteenPulseLoopWind.lean#L102)、[`wind`](Lean/FourteenPulseLoopWind.lean#L81)。两种情形允许并存。若每层每个内点只有至多两种可能颜色，则第二种不可免，见 [`binary`](Lean/FourteenPulseLoopResult.lean#L68)。内点排除了原五圈和五个第三点，见 [`deepSplit`](Lean/FourteenPulseLoopDeep.lean#L87) 和 [`deep`](Lean/FourteenPulseLoopDeep.lean#L106)。

## 一　图中的点和边各是什么

在同一个三元组 $(i,x,c)$ 上登记一件事，即此层的这份实现把点 $x$ 涂成颜色 $c$。只要 $2M_i(x,c)=N$，就把这个事件作为节点。边分三种。

| 节点的关系 | 两端的选择 |
|---|---|
| 同层、同点、不同色 | 互反 |
| 同层、相邻两点、同一色 | 互反 |
| 同点、第 $i$ 层 D 与第 $i+1$ 层 B，或第 $i$ 层 B 与第 $i+1$ 层 C | 相同 |

前两行来自互斥。每个事件各占一半，两者合计就占满整组。后一行来自同一份中间报告的交接。负闭路的意思是沿路遇到的互反边总数为奇数，回到同一节点会被要求作相反的选择。

## 二　为什么必须出问题

假定没有第一种分歧，也没有负闭路。在事件图的每个连通分量选一个基准，沿边传播。由于每条闭路中互反次数都为偶数，走不同路径不会打架。见 [`parity`](Lean/FourteenEqualEventsParity.lean#L54)。

严格多数照旧选，半数按传播所得的方向选。每个位置至少选中一个颜色。一个位置不可能选两个，实边两端也不可能选同一色。若其中有严格多数，另一端同色不到一半。若都是半数，互反边正好把它们分开。见 [`some_choice`](Lean/FourteenEqualEventsChoice.lean#L65)、[`forbid`](Lean/FourteenEqualEventsChoice.lean#L90)。

时间边使 D、B、C 的传递成立，外圈的 D 时刻集合也完全保留。于是重新得到一份十层闭合的逐点记录，与原有[十时刻整数环绕](ten-lift.md)矛盾，见 [`transfer`](Lean/FourteenEqualEventsPass.lean#L62)、[`impossible`](Lean/FourteenEqualEventsResult.lean#L71)、[`required`](Lean/FourteenEqualEventsResult.lean#L101)。

这个论证先把计数压成二选一，再检查二选一有没有全局相容的解。[下一步](time-unfold.md)要把整批原始记录重新放回去，才能知道负闭路必须绕过多少时间层。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
