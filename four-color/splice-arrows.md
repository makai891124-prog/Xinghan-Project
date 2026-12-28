# 把两份实现剪开，哪些改动必须一起走

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [两份实现](two-samples.md) · [三点联合表](three-readings.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

固定同一层的两份实现 $f,g$，它们有相同的五圈和边界第三点。保持所有物理顶点的身份，比较每个点的两列颜色。在一条真实边 $uw$ 上，若

$$
g(u)=f(w),
$$

就写一支箭头 $u\to w$。意思是 $u$ 若采用第二列，$w$ 就不能继续使用第一列。两端都是改动点，因为两列分别是合法着色。见 [`endpoints`](Lean/FourteenForcedChangeResult.lean#L43)。

## 一　有向闭包给出全部逐点拼接

在点集 $S$ 上读第二列，在其余位置读第一列。所得的整图着色合法，当且仅当

$$
u\in S,\quad u\to w\quad\Longrightarrow\quad w\in S .
$$

同一侧的边原先已经合法，跨过两侧的冲突恰好由箭头记下。这是 [`exact`](Lean/FourteenForcedChangeSplice.lean#L45)。两列在外圈和边界第三点相同，在有限支撑之外也相同。因此拼接后的两份报告确实还在原组。见 [`rim_same`](Lean/FourteenForcedChangeSplice.lean#L64)、[`pins`](Lean/FourteenForcedChangeSplice.lean#L69)、[`splice`](Lean/FourteenForcedChangeSplice.lean#L77)。

## 二　从不可达性构造第三份

若两个改动点 $u,w$ 之间从 $u$ 走不到 $w$，就把从 $u$ 出发沿箭头能走到的所有点作为 $S$。起点算入。这个集合自动向前封闭。得到的新实现，在 $u$ 采用第二列，在 $w$ 采用第一列，因而与原两份都不同。见 [`closure`](Lean/FourteenForcedChangeResult.lean#L40)、[`witness`](Lean/FourteenForcedChangeResult.lean#L47)。

假如还有交替点 $x$，且两列在 $x$ 上不同，那么第三份在 $x$ 上总会与其中一份相同。由[两份同读数的计数界](two-samples.md)得到 $N\ge4$，见 [`charge`](Lean/FourteenForcedChangeResult.lean#L54)。因此若只有两份实现，**所有改动点在有向图上强连通**。见 [`strong`](Lean/FourteenForcedChangeResult.lean#L68)。没有要求单支箭头本身能反向。

## 三　看一个三循环

在[两份实现互动图](root-pair.html)选第 1 层，按点号 $15,10,11$ 读。甲列是 $(C,A,D)$，乙列是 $(D,C,A)$。若从 15 号点开始读乙列，它要用 $D$，必须带动原先读 $D$ 的 11 号点，后者又带动 10 号点，最后回到 15 号点。这三支箭头的存在只用同一层的两列。它们与[十层事件图](equal-events.md)里的时间边含义不同。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
