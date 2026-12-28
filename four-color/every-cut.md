# 从哪里剪开十层，都要经过同样多的净穿越

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [时间展开](time-unfold.md) · [长度下界](cycle-length.md) · [单点闭路](solo-clock.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

在[对半事件图](equal-events.md)中，若一个负闭路的总时差是 $10k$，把十层从任意第 $j$ 层与上一层之间剪开。沿着真实交接顺序穿过切口算 $+1$，逆向算 $-1$。把同一闭路的所有穿越都计入，**每道切口的净穿越都恰好等于 $k$**。

让 $h_j(i)$ 是 $i-j$ 模十后在 0 至 9 中的代表。对一条事件边 $u\to w$，记层号为 $i(u),i(w)$，时间增量为 $\ell$，有向穿越量为 $F_j$。则

$$
\ell+h_j(i(w))-h_j(i(u))=10F_j .
$$

同层边两项都为零。时间边不跨切口时，高度差恰好抵消时间增量。跨过切口时，多出一整圈的正负十。沿整条闭路相加，高度差相消。见 [`jumpEdge`](Lean/FourteenEventBudgetCut.lean#L78)、[`net`](Lean/FourteenEventBudgetCut.lean#L97)、[`allCuts`](Lean/FourteenEventBudgetCut.lean#L106)。

由于[净时差非零](time-unfold.md)，每道切口都有实际的边穿过，见 [`crosses`](Lean/FourteenPulseLoopResult.lean#L78)。跨到第 $j$ 层一侧的传递只能落在 B 或 C 事件上。于是每个层号 $j$ 都有一个真实内点 $x$ 满足

$$
2M_j(x,B)=N\quad\text{或}\quad 2M_j(x,C)=N .
$$

见 [`across`](Lean/FourteenPulseLoopResult.lean#L84) 与 [`perLayer`](Lean/FourteenPulseLoopResult.lean#L105)。这个 $x$ 可以随层号变化。若把十层中这些点强行当成同一点，就会漏掉[沿实边走动](cycle-length.md)的另一种情形。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
