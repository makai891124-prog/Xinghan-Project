# 两半在途中相遇会发生什么

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [联合上界](joined-gates.md) · [相遇前后的空间含义](small-mass.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

沿用整盘无出口的假设。设某一层上有一个固定入端 $a$，恰好一半的实现读出 $a$，另一半统称为余部。写 $S=\{f:L(f)=a\}$。余部可能分成许多类。若一开始给定的是出端，先[向前传一层](half-bound.md)，就得到同样大小的一类入端。

## 出发和回到原层

走十步的规范换色 $F_{10}$ 把 $S$ 全部送到余部。余部和 $S$ 一样大，按原像计数，没有任何余部的起点能在余部结束。逐份得到

$$
f\in S\quad\Longleftrightarrow\quad F_{10}(f)\notin S .
$$

见 [`disjoint`](Lean/FourteenHalfGateToggle.lean#L55)、[`toggle`](Lean/FourteenHalfGateToggle.lean#L76)。这个等号情形多出来的恰好是反向那半句。

## 交换后半段

取 $f\in S$ 和 $g\notin S$。写 $f_j,g_j$ 为各自从第零步走到第 $j$ 步的结果。若在第 $k$ 步共享入端，取一条新轨迹

$$
f_0,\ldots,f_{k-1},g_k,g_{k+1},\ldots,g_{10}.
$$

当 $k>0$，上一帧的出端恰能接入 $g_k$。而 $g_{10}\in S$，可以接回 $f_0$ 的位置，整数环绕禁止这个圈。$k=0$ 和 $k=10$ 的端点情形也包括在 [`join`](Lean/FourteenHalfGateSwap.lean#L57)、[`blocked`](Lean/FourteenHalfGateSwap.lean#L83) 中。这个拼接只交换整帧，任一时刻的所有顶点都取自一份完整着色。

所以 $0\le k\le10$ 时，两半不能有相同入端。相同出端会给出下一步相同入端，因此在 $0\le k<10$ 时同样不可能。见 [`meeting`](Lean/FourteenHalfGateResult.lean#L69)、[`either`](Lean/FourteenHalfGateResult.lean#L77)。

这一条比“两个起点十步以后不同”强。两份实现可以共享许多个点，可以使用相同的阻挡边。失去的是在某个时间切口**交换整个后续轨迹**的自由。若初始类小于一半，余部仍有空位，上面强迫 $g_{10}\in S$ 的论证就断了。

[能否把规范轨道的结论交给任意改道](path-label.md)

[什么时候有机会占满一半](power-at-gate.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
