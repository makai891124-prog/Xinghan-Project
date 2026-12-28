# 同一个边界条件，可以有两种局部权

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [面展开](face-expansion.md) · [五点平方](odd-square.md) · [删去最后一张面](last-face.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

设 $T$ 为被选面，$k(T)$ 为对应的核重，$R(p)$ 为五处符号之和。我们真正想看见一份 $|R|=3$ 的标价能接上第二位。为此先在每项内直接数

$$
b(T)=\#\{p\in K_{D(T)}:\ |R(p)|=3\},\qquad
B=\sum_T(-1)^{|T|} b(T).
$$

若先固定 $p$ 再跨 $T$ 求带符号和，得到的数乘 $2^n$，恰是 $p$ 可以接上的第二位的份数乘 $2^m$。这里 $m$ 为面数，$n$ 为删中心后的顶点数。见 [`project`](Lean/FourteenMarkedFacesProjection.lean#L58)、[`expand`](Lean/FourteenMarkedFacesProjection.lean#L102)。因此 $B$ 非负。对原归约场景，$B>0$ 正好等价于放回中心，见 [`criterion`](Lean/FourteenMarkedFacesSurplus.lean#L61)。

## 只靠两两能否区分来计算

在边界五点的十对中，设有 $t(T)$ 对在全核上始终相同。不同的两点若能分开，挑一份能分开它们的核向量，用它去平移全核，恰好把两点同号和异号的向量一一配对。若不能分开，两点符号乘积恒为一。于是

$$
\sum_{p\in K_{D(T)}}(R(p)^2-1)
= (5-1)k(T)+2t(T)k(T)
=2(2+t(T))k(T).
$$

见 [`edge_read`](Lean/FourteenMarkedFacesSurplus.lean#L97)、[`per_set`](Lean/FourteenMarkedFacesResult.lean#L68)。这里的核包含了可能根本无法补完的报告。五处全同也要数进来。

再跨所有 $T$ 做带符号和。能补全的 $p$ 只剩 $R^2=1,9$ 两种。不能补全的 $p$ 正负相消，所以左边合计是 $8B$。除以二便有

$$
A=\sum_T (-1)^{|T|}(2+t(T))k(T)=4B.
$$

见 [`recover`](Lean/FourteenMarkedFacesSurplus.lean#L75)、[`exact`](Lean/FourteenMarkedFacesResult.lean#L89)。于是对所有归约场景证明 $A>0$ 等价于一般四色命题，见 [`disk`](Lean/FourteenMarkedFacesResult.lean#L100)、[`four_iff_adjusted`](Lean/FourteenMarkedFacesResult.lean#L108)。这里使用本项目对平面图与归约场景的定义，等价式本身没有提供严格性。

## 还可以在单项里看见差额

设 $c(T)$ 为核中五处全同的份数。单项中 $R^2$ 只会取 $1,9,25$，所以上述平方展开也给出

$$
(2+t(T))k(T)=4b(T)+12c(T).
$$

这最后一行是前一式的手算推论。它说明为何两种计权在总和里给同一问题，在某一次局部手术上却可能给出完全不同的引导。下一节的[全选情形](last-face.md)把差异放到最大，所有核向量在边界都同号。

[局部差额的 Lean 验证](whole-cluster.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
