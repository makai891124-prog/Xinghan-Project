# 分歧在第三点以内，按整批实现计数

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [十层表](ten-grids.md) · [多数规则](strict-majority.md) · [有向差](two-defects.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

在原问题的删心盘上，五个第三点可以从有向面表里选出。任意一条外圈有向边都至少属于一张三角面，见 [`choose`](Lean/FourteenInsideSplitSource.lean#L50)。给定一组这样的选点，原先的两份相容报告至少给一组非空的五位方向。支撑外的值可以同时补零，见 [`available`](Lean/FourteenInsideSplitSource.lean#L77)、[`start`](Lean/FourteenInsideSplitSource.lean#L87)。

**若整盘没有出口，对每一组非空方向单独作以下检验。** 用 $N$ 表示这一组完整着色的数量。十层中每层各有 $N$ 份实现，起点和五位同时按[规定](ten-grids.md)移动。

| 可以在一组中观察到的事 | 在无出口假设下的结论 |
|---|---|
| $N>0$ | $N\ge 2$ |
| $N$ 为奇数 | 有一层、一个内点，至少三种颜色分别出现过 |
| 每一层的每个内点都至多出现两种颜色 | 有一层、一个内点，两种颜色各出现 $N/2$ 次 |

这里的内点还排除了五个第三点，并要求确实位于支撑中。第一行给出直接的出口判据，若找到一组恰好只有一份实现，整盘必有出口。见 [`twice`](Lean/FourteenInsideSplitOdd.lean#L69)、[`singleton`](Lean/FourteenInsideSplitOdd.lean#L76)。最后两行见 [`three`](Lean/FourteenInsideSplitOdd.lean#L83)、[`half`](Lean/FourteenInsideSplitHalf.lean#L78) 和 [`odd_exit`](Lean/FourteenInsideSplitHalf.lean#L90)。

## 一　为什么一定越过第三点

任意一层的外圈点都有指定颜色，五个第三点也由该层方向和位置唯一恢复。这些点都有一色计数达到 $N$，无法承担[四种颜色都不过半的分歧](strict-majority.md)。见 [`rim`](Lean/FourteenTenSlicesInner.lean#L69)、[`shell`](Lean/FourteenTenSlicesInner.lean#L83)、[`excluded`](Lean/FourteenTenSlicesInner.lean#L91)。因此那个失去覆盖的真实边端点必在这十个点之外。内层在这里只表示点集的排除，没有额外假设十个点构成两条同心圈。

## 二　从数字回到完整着色

若 $N=1$，四个非负整数之和为 1，其中必有一项严格过半，矛盾。若 $N$ 是奇数，四项都不过半就意味着每一项严格小于一半，任意两项合计都不够。每个正计数都由真实着色见证，见 [`seen`](Lean/FourteenInsideSplitOdd.lean#L55)。所以无论先指定哪两色，都有另一色出现。

若该处只允许两色，则只剩精确等分。这个等分发生在同一张图、同一层、同一个原顶点。它没有把所有点的二选一变成独立硬币。各个点由哪几份实现共同支持，还要追踪它们之间的联合关系。

[删心盘入口](Lean/ThirteenCompletionScene.lean#L45)上的总结果是 [`real`](Lean/FourteenInsideSplitResult.lean#L65)、[`required`](Lean/FourteenInsideSplitResult.lean#L56)、[`exit`](Lean/FourteenInsideSplitResult.lean#L72)。这些限制仍不足以排除所有无出口假设，一般四色证明未完成。

[精确等分能否一致选择](equal-events.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
