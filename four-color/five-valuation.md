# 把能同时除掉多少次和除尽后的第一位分开

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [平方和](moments.md) · [只看原图的边](edge-equation.md) · [坐标的读法](same-plane.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

给非零整数 $a$ 写唯一分解

$$
a=5^r A,\qquad 5\nmid A.
$$

记 $r$ 为五进赋值，记 $A\bmod5$ 为第一非零位。整数可以为负，余数用 $0$ 到 $4$。零不用于这个分解。Lean 为了把函数写成全函数给零留了默认值，实际出现于所需三角形的点都会证明非零。见 [`split`](Lean/FourteenOrdersDivide.lean#L36)、[`unique`](Lean/FourteenOrdersDivide.lean#L61)、[`known`](Lean/FourteenOrdersDivide.lean#L71)。

## 一　一个会迫使全零的式子

若 $X^2\equiv2Y^2\pmod5$，则 $X,Y$ 都能被五整除。这里完全可以不列余数表。由二项展开归纳得到 $t^5\equiv t$，所以 $t^6\equiv t^2$。原式立方给出 $X^6\equiv8Y^6$，与原式相减得 $6Y^2\equiv0$。因此 $Y^2$ 及 $X^2$ 都归零，原数也归零。见 [`fifth`](Lean/FourteenFiveScalarFive.lean#L36)、[`anisotropic`](Lean/FourteenFiveScalarFive.lean#L50)。

对[四项平方和](moments.md) $E(a,b,c)$，若 $5\mid E$，有两种情况需要排除。

- 若 $a\equiv0$，就有 $(2b+c)^2-2c^2\equiv 2E\equiv0$。所以 $b,c$ 也归零，见 [`dark`](Lean/FourteenFiveScalarLocal.lean#L27)。
- 若 $a\equiv b$，代入 $E$ 得 $(2(a+c))^2-2a^2\equiv 2E\equiv0$。先得到 $a$ 归零，再用上一条。见 [`collision`](Lean/FourteenFiveScalarLocal.lean#L37)。

三个位置对称。于是任何一张三角形要么全零，要么三个值是两两不同的非零余数。若三角形沿共边连通，整图只需找到一个在边上的非零余数，就能排除所有全零面。见 [`propagate`](Lean/FourteenFiveScalarLocal.lean#L61)。在这种图上，一组齐次模五方程有非零解等价于可四色，见 [`exact`](Lean/FourteenFiveScalarResult.lean#L64)。

## 二　允许三角形用不同量级

进一步允许每张三角形的 $E$ 形如

$$
E=25^n\cdot5b,\qquad n\ge0,\quad 5\nmid b.
$$

若三点同时能除五，就全除一次，平方和除以二十五。这样只能做有限次。停下时平方和仍能被五整除，且不再全零。由第一节，三个余数都非零且两两不同。因而三个顶点各自的五进赋值恰相等。见 [`align`](Lean/FourteenOrdersCommon.lean#L45)、[`common`](Lean/FourteenOrdersCommon.lean#L63)、[`distinct`](Lean/FourteenOrdersScale.lean#L35)。

不同三角形沿同一条边接上时，不需要商量去除的次数。这个次数是顶点原整数的属性。每个连通分量里有边相接的点都用同一个次数，见 [`synchronized`](Lean/FourteenOrdersScale.lean#L52)。但 $E$ 本身的赋值不必因此相同。

顶点最后只报 $A\bmod5$，已有四个非零选择且相邻点不会报同样的值。反过来，四色给出 $1,-1,2,-2$，每面平方和都是 $10$。若每条边至少属于一个三角形，无须三角形彼此共边连通，见 [`exact`](Lean/FourteenOrdersResult.lean#L53)。一般归约版本见 [`four_iff_odd`](Lean/FourteenOrdersResult.lean#L75)。

## 三　有理数和任意实数之间

若顶点报告有理数且每面 $E=10$，在有限图上取共同非零分母 $d$，整数分子满足 $E=10d^2$。因为 $d^2$ 含偶数个因子五，第二节直接适用。Lean 的有理表述正是这份通分后的等式，见 [`scaled`](Lean/FourteenOrdersResult.lean#L61)。实数常数解在[前篇](moments.md)已经展示。

做到这里，能够判别一份标价能否区分相邻点。至于平面图为什么总能取得这样的标价，仍须用到平面性的实质约束。下篇会把三角形也撤掉，看看一个原顶点到底有多少自由。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
