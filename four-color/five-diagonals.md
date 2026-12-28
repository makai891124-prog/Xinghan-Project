# 五条对角线，先扣掉一次必有的复用

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [主文](kernel-field.md) · [两点系数](kernel-probes.md) · [亲手检查](kernel.html) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

在删中心后的同一张图上，五个邻点依序记为 $y_0,\ldots,y_4$，下标模五。只看 $y_i$ 与 $y_{i+2}$，称为第 $i$ 个对角位置。没有向图中添加任何边。对一份合法着色 $g$，记

$$
h_i=[g(y_i)=g(y_{i+2})],\qquad H(g)=\sum_i h_i .
$$

## 一　每一份实现只贡献零或一

五点只用四个名字，至少有一处重复。相邻点不能重名，故 $H\ge1$。若第 $i$ 处和第 $i+2$ 处都重复，$y_i$ 与 $y_{i+4}$ 就会同色，它们本来相邻。因此 $h_i+h_{i+2}\le1$。五项相加给出 $2H\le5$，所以 $H\le2$。见 [`at_least`](Lean/FourteenFiveProbesHits.lean#L63)、[`unshared`](Lean/FourteenFiveProbesHits.lean#L75)、[`at_most`](Lean/FourteenFiveProbesHits.lean#L82)。

五环里一个名字不能出现三次。恰好重复两处时环上用三个名字，空出的那个可以放回中心。只重复一处则环上用满四名。形式化证明还核对了反方向，如果已经有中心色，就必须有两处复用。见 [`two`](Lean/FourteenFiveProbesTwo.lean#L59)、[`positive_iff`](Lean/FourteenFiveProbesExits.lean#L56)。

因此所有可放回中心的实现数为 $B=\sum_g(H(g)-1)$。这里对删点图的**全部**合法着色求和，内部不同而边界相同时仍分别计入。没有按是否能延拓预筛样本。

## 二　一次换序

用 $C_i$ 表示[两点系数](kernel-probes.md) $C_{y_i y_{i+2}}$，仍在同一张删点图上。定义

$$
M=Z+3\sum_{i=0}^4 C_i .
$$

把五次 $4^n(3C_i+Z)=2^{m+1}4N_{y_i y_{i+2}}$ 相加，减去四倍的总量公式。由 [`add_back`](Lean/FourteenFiveProbesResult.lean#L50)、[`normalize`](Lean/FourteenFiveProbesResult.lean#L57) 得

$$
4^n M=2^{m+1}\,4B .
$$

所以 $M$ 非负，且 $M>0$ 等价于双重复用。见 [`iff_margin`](Lean/FourteenFiveProbesResult.lean#L74)。接到已有的有限图归约后，[`four_iff_margin`](Lean/FourteenFiveProbesResult.lean#L89) 证明了对所有归约场景的严格性与整个四色目标等价。

## 三　不能跳过的临界值

如果删点图本来就有解，$Z>0$。这还允许五项之和恰好为 $-Z/3$。只知道每个 $3C_i\ge-Z$ 无法排除取等。这里要找的是同一张图上五项合起来的**严格**约束。

[把五项改读成一个奇数的平方](odd-square.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
