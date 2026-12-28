# 沿一条边交接时，独立方向的数目也传了过去

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [从二值问题开始](free-axes.md) · [两端的联合容量](joined-gates.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

以 $m(f)$ 表示不接外圈的 $AC$ 分量数，以 $k(f)$ 表示不接外圈的 $AD$ 分量数。每一项都在完整实现 $f$ 自己的图上计算。两个交界读数的重数分别为 $2^{m(f)},2^{k(f)}$。

下面加上整盘无出口的假设。[逐步交接](half-bound.md)已经得到，当本帧的出端等于下一帧的入端时，这两类具有相同的实现数。所以

$$
R(f)=L(g)\quad\Longrightarrow\quad k(f)=m(g).
$$

见 [`transmit`](Lean/FourteenGateRanksResult.lean#L71)。这里只断言两个分量数相同，未规定两张图中某个分量的名字要传给哪个分量。

## 原图如何约束这些指数

设同组共 $N$ 份。即使只挑到 $m$ 个不相连的自由 $AC$ 分量和 $k$ 个不相连的自由 $AD$ 分量，未必已经挑全，也有

$$
2^{m+1}+2^k\le N+1,\qquad 2^m+2^{k+1}\le N+1 .
$$

见 [`combined`](Lean/FourteenGateRanksResult.lean#L81)。只看其中一种就得到 $2^{m+1}\le N$，见 [`single`](Lean/FourteenGateRanksResult.lean#L96)。例如三个自由 $AC$ 分量令同入端至少有八份，十步后的去处还要有八个位置。

取等号时也能反过来限制图形。只要有一条交界读数占满半组，整组大小就必是正指数的二次幂，见 [`half_power`](Lean/FourteenGateRanksResult.lean#L113)。因而 $N=6$ 时不可能有三份相同的入端，$N=10$ 时至多有四份。$N$ 为二次幂并不保证某一条读数能达到上界。

上面两条不等式没有要求两批分量互不接触。把它们一起画回原图，还能得到[不接触时相乘](mixed-axes.md)和[有接触时按分支求和](branch-total.md)的限制。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
