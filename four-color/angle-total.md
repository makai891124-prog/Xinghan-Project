# 只算路径的接合，差额为什么还可能是零

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [沿角画线](angle-paths.md) · [内部的类](angle-count.md) · [去掉全同面](one-by-one.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

在项目的五边界归约中，给每一批选面 $T$ 做以下操作。相邻的两张都选或都不选，过公共边时留在原端点。只选一张，过边时交换端点。外面当作没选。面内始终沿角接合。详细规则见[路径定义](angle-paths.md)。

现在只做两次计数。

* 外面五处中，有多少处沿接合线到不了其余四处，记作 $h_T$。
* 真实边上出现的接合类中，有多少类从五处都看不到，记作 $I_T$。

定义

$$
P=\sum_{T\subseteq F}(-1)^{|T|}h_T\,2^{I_T}.
$$

若一张面表有相同内容的条目，求和仍按出现位置选择。沿角数类时才真正消掉成对的边。

## 一　与原问题对照

前文的 $B$ 是[带符号的四比一核报告总数](boundary-weight.md)。每个可单独亮起的外点，同一组外观有 $2^{I_T}$ 种内部指定，亮暗整体互换又给一倍，见[逐类计数](angle-count.md)。所以

$$
B=2P,\qquad P\ge0 .
$$

见 [`term`](Lean/FourteenPurePathsResult.lean#L97)、[`exact`](Lean/FourteenPurePathsResult.lean#L103)、[`nonnegative`](Lean/FourteenPurePathsResult.lean#L111)。右边的 $P$ 完全可以从接合路径得到。它把一个顶点标价问题改写成了一个整数不等式。

## 二　最容易多走的一步

$P>0$ 等价于本盘能实现归约所需的双重复用，见 [`disk`](Lean/FourteenPurePathsResult.lean#L121)。对项目规定的全部归约场景证明严格为正，等价于[项目的一般四色命题](Lean/FourteenPurePathsResult.lean#L129)。**这个严格性尚未证明。**

正负号取决于选了几张面，内部的每个自由类都会使权重翻倍。互补项有同样的 $I$，却可能由负的一侧给出更多外部单点。[六点手算](ring-six.md)中只选一面的那一侧就会这样。因而只找出一些外部单点，还不足以推出总和严格为正。

下一步把求和次序倒过来。若固定顶点报告后能找到一张全同的面，就可以把这份报告牵涉的所有项[逐对消去](one-by-one.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
