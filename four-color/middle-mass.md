# 把首尾四层算掉，还差哪一个严格不等式

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [为什么单选为负](one-triangle.md) · [盘上的独立性](outer-classes.md) · [六点手算](ring-six.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

仍在原项目的归约场景里。记总面数为 $m$，$c_0$ 为所有五处全同、内部任意的顶点报告数，$b_T$ 为选面 $T$ 的核中四比一的报告数。用普通整数计带符号和

$$
B=\sum_T(-1)^{|T|} b_T,\qquad
H=\sum_{2\le |T|\le m-2}(-1)^{|T|} b_T.
$$

这里 $H$ 只数选中与余下都至少有两张面的情形。

## 一　先把四层写全

| 选面数 | 合计贡献 | 依据 |
|---|---|---|
| 零 | $5c_0$ | 每个边界位置可以单独点亮 |
| 一 | $-(5m+5)c_0/4$ | 全部面一共碰到五条外环边 |
| $m-1$ | 零 | 对侧一张面无法绑定任何隔位点 |
| $m$ | 零 | 全选只剩外五环 |

前两行见 [`empty`](Lean/FourteenFirstMassBill.lean#L128)、[`exact`](Lean/FourteenFirstMassResult.lean#L135)，后两行见 [`top`](Lean/FourteenMiddleMassTop.lean#L110)。单张面至多占一条外边，故 $m\ge5$，四层互不重叠，见 [`length`](Lean/FourteenFirstMassResult.lean#L107)。

## 二　精确差额

$$
4H=5(m-3)c_0+4B .
$$

这一步由 [`decomposition`](Lean/FourteenMiddleMassResult.lean#L107)、[`exact`](Lean/FourteenMiddleMassResult.lean#L121) 给出。有两种不同的结论。

* **已证明**　$4H\ge5(m-3)c_0$。由[换序计数](boundary-weight.md)，先固定一位顶点报告，跨所有面表求和，每份留下的数都非负。于是 $B\ge0$。见 [`nonstrict`](Lean/FourteenMiddleMassResult.lean#L129)。
* **待证明**　$4H>5(m-3)c_0$。在每一个归约场景里，这等价于能把中心放回去。对所有这样的场景同时成立，才等价于本项目的一般四色命题。见 [`disk`](Lean/FourteenMiddleMassResult.lean#L140)、[`four_iff`](Lean/FourteenMiddleMassResult.lean#L149)。

下界已经把首尾损失全部补回。它来自同一个非负计数，单靠这次移项不能断言还会多出哪怕一份实现。

## 三　下一次该把什么接回去

互补约束固定一对 $T,U$，能算出这一对允许哪些边界簇。[单选结果](one-triangle.md)提醒我们，正负相消还要把**不同的互补对**放到一起。若在同一张盘上从 $T$ 切换一面，同时从 $U$ 反向切换同一面，哪些角上的接法能留住、哪些簇会裂开或合并、全同重数是否跟着改变，就成了可追踪的问题。只比较每一对各自允许的位数，还没有排除中间层恰好取等。

[所有三角形同时非全同](weak-sides.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
