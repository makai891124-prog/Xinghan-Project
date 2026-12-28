# 每个负项各有去处，为什么还会不够

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [切换一张面](triangle-toggle.md) · [保留边界](boundary-weight.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

把面展开依选面数分层。记空项的权为 $k_\varnothing=2^n$，面数为 $m$，单面和双面项的绝对值总和分别为 $B_1,B_2$。这里先数删中心后的图。

只选一个面，三点必须同值，另外两份差被消去。因此每个单面项的权都等于 $k_\varnothing/4$。只准向下删时，这 $m$ 个负项能指向的正项全是同一个空项。只要 $m\ge5$，就有

$$
B_1=\frac m4 k_\varnothing> k_\varnothing.
$$

见 [`single`](Lean/FourteenLayerBudgetSingle.lean#L83)、[`cost`](Lean/FourteenLayerBudgetResult.lean#L56)、[`obstruction`](Lean/FourteenLayerBudgetResult.lean#L66)。这排除了一个直觉很强的方案。即使允许拆分每个负项，只能往下删一张面仍然不够。

## 加回上方一层

在单面上再加一面，最多再丢一个四倍。若两面共边，原核已在共边两端恒同，第二面不会使核重降低。因此任意双面项至少重 $k_\varnothing/16$，共边时至少重 $k_\varnothing/4$。见 [`two`](Lean/FourteenLayerBudgetPair.lean#L55)、[`adjacent`](Lean/FourteenLayerBudgetPair.lean#L82)。

只用较弱的那个界就有

$$
k_\varnothing-B_1+B_2\ \ge\
\left(1-\frac m4+\frac{m(m-1)}{32}\right)k_\varnothing
=\left(\frac38+\frac{(m-4)(m-5)}{32}\right)k_\varnothing.
$$

整数 $m$ 不会落在四与五之间，故最少还留八分之三。见 [`excess`](Lean/FourteenLayerBudgetResult.lean#L97)、[`first_three`](Lean/FourteenPartialSumResult.lean#L94)。若记选三张及以上的带符号和为 $H$，便有 $8P\ge3k_\varnothing+8H$，见 [`residual`](Lean/FourteenPartialSumResult.lean#L107)。

## 这离放回中心有两道距离

高层的带符号和还没有被这个下界控制。更要紧的是，即使 $P$ 为正，得到的也是删中心后的一份四色，还要看五个邻点用了几个名字。下一节给出[保留五处读数的两种权](boundary-weight.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
