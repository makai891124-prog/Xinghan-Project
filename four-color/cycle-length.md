# 为什么绕一圈至少需要十五条事件边

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [切口守恒](every-cut.md) · [取等的情形](solo-clock.md) · [点十五上的例子](one-point-loop.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

[时间净位移](time-unfold.md)给了十条时间边的下界，但 D、B、C 的传递不能连续走得任意长。给相对颜色加上一个小的整数高度

$$
r(D)=0,\quad r(B)=r(A)=1,\quad r(C)=2.
$$

取一条有向事件边 $u\to w$。令 $\ell$ 为时间增量，$s$ 在原图顶点发生改变时取 1，其余为 0。直接有

$$
\left|3\ell+r(w)-r(u)\right|\le 2-2s.
$$

* 时间边始终在同一个原顶点上。沿真实方向走，颜色高度降一，反向则升一。左边恰好为 2。
* 同层同点换颜色时，只有高度差，绝对值至多 2。
* 经过原图实边时，事件层号相同，颜色也相同。左右两边都为 0。

见 [`grade`](Lean/FourteenEventBudgetPay.lean#L76)、[`pay`](Lean/FourteenEventBudgetPay.lean#L79)。令 $m$ 为事件边总数，$S$ 为其中实际改变原顶点的次数。闭路的高度差首尾消去，对总时差 $10k$ 得到

$$
30|k|\le 2m-2S,\qquad m\ge15|k|+S.
$$

见 [`sum`](Lean/FourteenEventBudgetPay.lean#L99)、[`bound`](Lean/FourteenEventBudgetBound.lean#L98)。负闭路上 $k\ne0$。离开一个顶点后想回来，改变原顶点的次数不可能恰好为 1。于是任何简单负闭路至少十五条事件边，经过多个原顶点的至少十七条。十五条取等时，整条路只停在一个原顶点，且 $k=\pm1$。见 [`minimum`](Lean/FourteenEventBudgetBound.lean#L105)、[`sharp`](Lean/FourteenEventBudgetBound.lean#L116)。

这里统计的节点是层号、顶点、颜色三个坐标合成的事件。十五个不同事件可以共享一个原顶点。[点十五的例子](one-point-loop.md)恰好实现十五条，十七条只是跨点情形已证的下界。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
