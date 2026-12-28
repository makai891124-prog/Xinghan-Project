# 只保留奇偶以后，仍然有四个独立方向

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [四维量怎样算](four-directions.md) · [互动图](four-directions.html) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

[面偶总和](four-directions.md)是奇整数。于是必有一对面，它们给出的四个方向形成奇行列式。两数异号也不妨碍这个推断，所有偶数相加永远是偶数。见 [`exists_odd`](Lean/FourteenExteriorSum.lean#L80)。

## 一　逐个检测坐标系数

记四个方向为 $P,Q,R,T$，按行写成矩阵，行列式为 $d$。如果有整数关系

$$
iP+jQ+kR+lT=2U,
$$

用左边替换矩阵第一行。行列式对这一行线性，含重复行的项全部消失，得到 $i d$。换用右边算，同一个值是二的倍数。因 $d$ 为奇数，$i$ 为偶数。对另三行分别做一次，四个系数全为偶数。见 [`first_even`](Lean/FourteenFourDirectionsRank.lean#L37)、[`full`](Lean/FourteenFourDirectionsRank.lean#L51)。

这就是四个方向在模二下线性无关。若保留整数，用右边为零的等式同样可以证明整数线性无关，这时 $d\ne0$ 就够。见 [`full_int`](Lean/FourteenFourDirectionsRank.lean#L71)。

## 二　为何连方向相同也要排除

面 $f$ 在模二下的三条边差是 $P,Q,P+Q$，面 $g$ 的三条是 $R,T,R+T$。任何一侧的一条等于另一侧的一条，都会得到上一节禁止的关系。方向翻转在模二下没有区别。

所以六条边的模二变化向量两两不同，且全非零。跨面的排除见 [`distinct`](Lean/FourteenFourDirectionsSeparate.lean#L54)，面内的排除由线性无关立即得到。特别地，若两面在原图共边，它们必定读到相同的模二差，见 [`away`](Lean/FourteenFourDirectionsSeparate.lean#L62)。共边时整数行列式本身也是零，见 [`shared`](Lean/FourteenExteriorBasic.lean#L75)、[`shift`](Lean/FourteenExteriorBasic.lean#L84)。

## 三　量词放在哪里

每次选好四列，边界若给出奇总量，就能指出这样的一对面，见 [`choose`](Lean/FourteenFourChartResult.lean#L50)。若换一批顶点读数，即使五个外点完全不变，承担这个体积的面也可能改变。没有证明哪两张面能承受所有换法。

[十六点盘](volume-example.md)上甚至会遇到非零偶数。它们并未失去实数上的四维体积，却在只报告奇偶时少了可区分的方向。这里可以看清楚，采用哪一种标价会改变“独立”一词所能保证的内容。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
