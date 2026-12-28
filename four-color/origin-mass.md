# 四次跳动怎样读回一点的权重

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [联合命中](joint-hit.md) · [双控制索引](origin-notes.md) · [一条直线](axis-budget.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

若认不出前后两次看到的是否为同一点，但能数出一个象限里一共有多少点，可以采用另一种读法。这一页的对象是有限的整数点表，允许重复出现，也允许带整数权重。

取任意非零整数方向 $b=(b_1,b_2)$。用

$$
u=b_1 x+b_2 y,\qquad v=b_1 y-b_2 x
$$

作坐标。这个变换只多了一个公共正比例，它的行列式是 $b_1^2+b_2^2$，故不同点仍然不同。见 [`back`](Lean/FourteenGridWindowPair.lean#L30)、[`faith`](Lean/FourteenGridWindowPair.lean#L33)。

## 保留一个象限

先用 $++$。记 $M(s,t)$ 为 $u\ge s$ 且 $v\ge t$ 的所有点的权重和。把原点沿两个方向各移动一次，得到

$$
M(s,t)-M(s+1,t)-M(s,t+1)+M(s+1,t+1).
$$

把一个点放进这四项。若它在第一项以外，贡献为零。若它越过了任意一道新阈值，正负项抵消。只有坐标恰好为 $(s,t)$ 的点会保留它原来的权重。见 [`one_point`](Lean/FourteenOriginMassMixed.lean#L67)、[`isolate`](Lean/FourteenOriginMassMixed.lean#L84)。

目标符号若有负号，相应的不等式反过来，步长也换成 $-1$。实现中把投影乘二，把界移到相邻两格之间，所有点都避开轴。见 [`clear`](Lean/FourteenOriginMassMixed.lean#L50)、[`exactly`](Lean/FourteenOriginMassMixed.lean#L56)、[`jump`](Lean/FourteenOriginMassMixed.lean#L60)。

## 哪些选择可以不同

四项为同一次混合差分，须共用坐标方向、目标象限和同一份点表。轮到读取下一个点时，可以重新选择方向和象限。只要按对应的坐标取四项，结果与选择无关。见 [`rotate`](Lean/FourteenOriginMassResult.lean#L41)。每次计数用单位权重，则混合差分为正恰好表示该点在图上。见 [`read`](Lean/FourteenOriginMassResult.lean#L46)、[`recover`](Lean/FourteenOriginMassResult.lean#L50)、[`same_mass`](Lean/FourteenOriginMassResult.lean#L57)。

例如用方向 $(3,-2)$，目标象限 $+-$，读取[五点图](joint-hit.md)的中心，差分为一，见 [`sample`](Lean/FourteenOriginMassResult.lean#L64)。这里利用了计数。只保留象限有没有点，重数已经丢失。此处也没有把有限点的权重直接换成连续图形的面积。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
