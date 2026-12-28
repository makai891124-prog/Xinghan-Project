# 一条直线上，T 次观测能分清多少种历史

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [移动原点](moving-origin.md) · [双控制索引](origin-notes.md) · [相邻区域共用标架](common-frame.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

每个时刻对平面所有点使用同一架坐标。一架有两个符号位。把同一个点在 $T$ 个时刻的符号连起来，得到这个点的历史。各时刻可以任意平移和旋转，最终考察一串共同使用的标架。

这一页只沿一条直线取点。结论是**至多分清 $2T+1$ 种不同的历史，而且这个数可以达到**。这里数的是同一列点之间的不同读数，没有在给地图区域配色。

## 每一根轴只能贡献一次改变

把直线参数写成 $p(t)=a+tb$。在任意一刻，任一坐标超过阈值的条件都是

$$
A+rt\ge d.
$$

若 $r>0$，符号只可能由负到正。若 $r<0$，方向相反。若 $r=0$，它始终不变。零统一按非负处理。见 [`affine`](Lean/FourteenAxisBudgetAxis.lean#L50)、[`reading`](Lean/FourteenAxisBudgetAxis.lean#L54)。

沿直线按参数非降的次序走。把上升的符号从负到正记作 $0$ 到 $1$，下降的符号反过来记。这样每一位都不下降。所有时刻的位值相加，从零到 $2T$ 之间取值，历史只要改变，总值就严格变大。见 [`mono`](Lean/FourteenAxisBudgetAxis.lean#L61)、[`follows`](Lean/FourteenAxisBudgetBound.lean#L34)、[`strict`](Lean/FourteenAxisBudgetBound.lean#L48)。于是不同历史至多有 $2T+1$ 个，见 [`ceiling`](Lean/FourteenAxisBudgetBound.lean#L54)。

## 让两个交点错开

看横轴上 $(0,0),(1,0),\ldots,(2T,0)$。在第 $k$ 次观测，$k$ 从零到 $T-1$，取方向 $(1,-1)$。两坐标先放大到两倍，点 $(i,0)$ 在这架方向里的两项都是 $2i$。将两根轴的阈值选成 $4k+1$ 和 $4k+3$。沿着这列点走，它们分别在第 $2k$ 与第 $2k+1$ 个间隙开始改变读数，恰好不重合。所有点都在轴外。

对于 $i<j$，取 $k=\lfloor i/2\rfloor$ 就有一架坐标能把它们分开。见 [`clear`](Lean/FourteenAxisBudgetResult.lean#L23)、[`step_read`](Lean/FourteenAxisBudgetResult.lean#L28)、[`separates`](Lean/FourteenAxisBudgetResult.lean#L33)、[`sharp`](Lean/FourteenAxisBudgetResult.lean#L45)。整数版的最优性等价式见 [`optimal`](Lean/FourteenAxisBudgetResult.lean#L56)。

形式化使用整数点、整数方向、整数阈值和整数参数。上界用到的单调性在实直线上同样成立。这个界针对同一串标架和同一条直线。每簇各用各的标架，或在平面上任意挑点，已经换了条件。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
