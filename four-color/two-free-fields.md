# 两簇读数什么时候真能独立改变

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [主文](kernel-field.md) · [带符号和](signed-kernel.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

在有限的原图上给定第一位 $p$。怎样使上一节的方程只剩两类互不干涉的读数？这件事能直接做，无须先假定图有嵌入或度量。

## 一　有来有回的换元

以下各位的加法都是异或，乘法是两位同为一才取一。由旧的 $q,t$ 定义

$$
r_x=t_x+p_xq_x,\qquad u_x=r_x+q_x.
$$

反过来 $q_x=u_x+r_x$，$t_x=r_x+p_xq_x$。这两步都是在一个点上完成，沿不同的边读到这个点时，绝不换一套公式。边条件随之成为

$$
0=1+r_x+r_y+(p_x+p_y)(q_x+q_y).
$$

| 这条边的第一位 | 它要求什么 | 另一份读数 |
|---|---|---|
| $p_x=p_y$ | $r_x\ne r_y$ | 不问 $u$ |
| $p_x\ne p_y$ | $u_x\ne u_y$ | 不问 $r$ |

见 [`separate`](Lean/FourteenIndependentFieldsSplit.lean#L42) 和 [`split`](Lean/FourteenIndependentFieldsSplit.lean#L52)。给 $u$ 取 $p$ 总能满足第二行。第一行满足时，$(p,r)$ 正好是一份合法四色。另一条证明把八个局部状态分成两层，每层四个名字，见 [`prism`](Lean/FourteenSignedSumPrism.lean#L45)、[`lift`](Lean/FourteenSignedSumPrism.lean#L59)、[`lower`](Lean/FourteenSignedSumPrism.lean#L64)。

## 二　相乘需要一个理由

记 $P_p$ 为固定第一位后可以补成四色的第二位数。记 $F_{\ne}(p)$ 为只在第一位不同的边上要求两端**相等**的二值场数。以 $u=p$ 为起点，任何另一份满足第二行的 $u$ 与之相差一个沿这些边恒定的场。每个连通分量可以一起翻动，孤立点也算一个分量。

所以 $L_p=P_p F_{\ne}(p)$。若第一行也有解，$P_p$ 同样等于沿同位边恒定的场数 $F_{=}(p)$。结合带符号和，得到

$$
4^nS_p=2^m P_p F_{\ne}(p).
$$

这里的相乘来自两个可逆变换和分开的边约束。只说两个方向在选定坐标中正交，推不出这个等式。Lean 先在支撑表内证明平移是置换，再在同一份 $p$ 下换序计数。见 [`translate`](Lean/FourteenIndependentFieldsTranslate.lean#L61)、[`two`](Lean/FourteenIndependentFieldsSplit.lean#L67)、[`freedoms_count`](Lean/FourteenIndependentFieldsResult.lean#L50) 和 [`formula`](Lean/FourteenIndependentFieldsResult.lean#L70)。

## 三　哪些自由度仍然耦合

可以分别改变 $r,u$ 的条件是 $p$ 已经固定。若把 $p$ 在一个点翻过来，那一点所有相邻边都要交换上表的行。不能拿两份不同的 $p$ 上各自最有利的解拼成一份。

[三角形怎样收回一份局部自由度](triangle-count.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
