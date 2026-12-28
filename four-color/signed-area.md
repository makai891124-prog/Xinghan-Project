# 两条路相遇，怎样辨别穿过与退回

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [穿面路径](edge-directions.md) · [把坐标拿走](frame-fields.md) · [两个真实的根](root-strip.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

沿五圈取两条交错的穿面路径。把各自允许的边集收缩到从相应起点可达的范围，分别做整数积分。用首点作零，把非零处记成一。于是每个真实顶点 $x$ 获得两位 $p(x),q(x)$，每一位都只能在对应的范围内改变。见 [`chart_of`](Lean/FourteenAreaChart.lean#L72)、[`two_levels`](Lean/FourteenHingeResult.lean#L49)。

| 位置 | 0 | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- | --- |
| $p$ | 0 | 0 | 0 | 1 | 1 |
| $q$ | 0 | 1 | 1 | 1 | 0 |

把同一个点在两次观测中的读数配成一对，记 $X_x=(p(x),q(x))$。五个外圈点的像沿单位方形顺时针走一圈，其中停了一步。**这个方形画在读数空间中。** 多个点允许投到同一角，原地图上的边可以是曲线，不需要测量真实的长度或面积。

## 一　先算整张表，再问这个数落在哪里

对一个定向三角面 $(x,y,z)$ 记

$$
d(x,y,z)=\det(X_x,X_y)+\det(X_y,X_z)+\det(X_z,X_x).
$$

这是投影三角形的两倍有向面积，退化时为零。所有面的值相加，共用边以相反方向各出现一次，全部抵消。五条圈边剩下 $-2$。见 [`net`](Lean/FourteenAreaNet.lean#L83)。

三点投到三个不同角时，恰有一条边让两位同时改变，称为对角边。把这个面的数全部记在那条边上。退化面的数为零，无需给它指定唯一的边。外圈没有对角边，每个内部对角边都有两个真实侧面，于是

$$
\sum_{\text{内部对角边 }xy}\big(d(x,y,z)+d(y,x,w)\big)=-2.
$$

这里的 $z,w$ 必须是 $xy$ 两侧原来的第三点。见 [`tri_bill`](Lean/FourteenAreaSum.lean#L44)、[`exact_net`](Lean/FourteenAreaSum.lean#L84) 和 [`pair_witness`](Lean/FourteenAreaResult.lean#L51)。因此至少一对的和为负。只看交会次数的奇偶，会丢掉同向和反向的分别。

## 二　什么时候能让两侧都承担负一

取[上一节末尾](edge-directions.md)的方向表。$p$ 在方向 $2$ 的边上不变，$q$ 在方向 $0$ 的边上不变。两位都变只能发生在方向 $1$ 上。若一张面有读数，且 $xy$ 的方向为 $1$，有

$$
d(x,y,z)=s(x,y,z)\,(p(y)-p(x))(q(y)-q(x)).
$$

见 [`area_sign`](Lean/FourteenHingeSign.lean#L55)。$s$ 为该面按原表循环方向读出的正负号。掉转共同边的方向，两个差都反号，乘积不变。

现在加上明确条件，**方向为 $1$ 的边不挨空面**。前面和为负的那一对中，两边的面各有非零读数，两个差也都是正负一，所以两项必定各为 $-1$。两侧在原表中的面符号相同，两个第三点有别。见 [`paired_contact`](Lean/FourteenHingeContact.lean#L58)、[`pure_contact`](Lean/FourteenHingeContact.lean#L77)。

## 三　把所有前提放回原位

[`strong`](Lean/FourteenHingeResult.lean#L71) 同时要求五轮场景、假定没有出口、互补簇在边界可见、这一簇的圈边方向依次为 $2,2,0,2,0$，以及方向 $1$ 不挨空面。这时存在一条内边，同时从两组对应的圈边可达，且两侧贡献都为 $-1$。

最后这个不挨空面的条件并不来自任意两份记录的机械相减。下一篇从同一份真实着色中[选取两个根区](root-strip.md)，直接构造满足这些条件的两簇。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
