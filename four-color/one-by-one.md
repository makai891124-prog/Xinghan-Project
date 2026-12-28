# 把含有全同面的整份报告成对消去

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [角的总计数](angle-total.md) · [边界计权](boundary-weight.md) · [五处至少三处](weak-sides.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

## 一　先固定顶点，再变动面

固定顶点的一位报告 $p$，面表中某一张三角形 $f$ 三处读数相同。其他面任意选。现在问，多选上 $f$，是否影响 $p$ 通过核条件？

在 $f$ 的每个顶点，新加的两条边通向两个相同的值。无论这两个值是一还是零，通向一的数目都只差偶数。其他点不变。所以通过和不通过都保持。选面的奇偶翻转，贡献恰好相消。见 [`membership`](Lean/FourteenMixedFacesPair.lean#L97)、[`cancel`](Lean/FourteenMixedFacesPair.lean#L108)。

若同一份报告有许多全同的面，**只挑其中一处，固定这处，配遍其余选择**。这样每一项都只配一次。于是那份报告的整笔账为零。即使给不同报告各自加上任意整数权，结论仍成立，见 [`annihilate`](Lean/FourteenMixedFacesResult.lean#L89)、[`simultaneous`](Lean/FourteenMixedFacesResult.lean#L102)。

## 二　再换回按面计数

令 $A_T$ 为针对所选面 $T$ 的核报告数，额外要求五处四比一，且原面表中的**每一张面**都读出两个值，包括没有入选的面。则

$$
B=\sum_{T\subseteq F}(-1)^{|T|} A_T .
$$

见 [`kept`](Lean/FourteenMixedFacesResult.lean#L124)。过滤前后同一项通常不同。正确的等号在合计以后成立。

也可以始终在[角的等价类](angle-paths.md)上工作。检验面 $xyz$ 时，找 $xy,yz$ 这两条边的格子。至少有一条边的出发和到达两格相异，恰好表示这张面通过。见 [`at_face`](Lean/FourteenAngleFilterRead.lean#L102)。保留这些赋值来数，每一项都与上面相等，见 [`all`](Lean/FourteenAngleFilterRead.lean#L117)。总计仍为 $2P$，见 [`exact`](Lean/FourteenAngleFilterResult.lean#L96)。

## 三　请分清三种要求

| 要求 | 查哪些对象 |
|---|---|
| 面表中没有全同面 | 只查列出的三角面 |
| 图中没有全同三角形 | 还要查围住其他点的三角形 |
| 可以补出第二位 | 所有同号边的两端都要能写不同的第二位 |

[两份报告同步换向](agree-switch.md)保持第二行，因此也保持第一行。Lean 的 [`retained`](Lean/FourteenWeakBoundaryResult.lean#L121) 把相应单点报告接回本节的筛选条件。[五环例子](weak-gap.md)说明为什么最后一行还需要另做工作。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
