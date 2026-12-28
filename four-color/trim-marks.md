# 同一第一位下，哪些标记可以一起消掉

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [精确还原](mark-lift.md) · [同号邻接](switch-signs.md) · [全部旧搭配](shared-pairs.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

先把逐面重新填边的操作放在一边。给一批三角面 $A$ **同时**反号。记 $\partial A$ 为恰好一侧在 $A$ 中的内边集合，不计五圈边。只有这些边上的同号判断会翻转。标记集变成

$$
T'=T\mathbin{\triangle}\partial A .
$$

右边是对称差。本文谈的标记都是内边上的一个子集。

## 一　这条式子能描述所有变化吗

任意两份满足内点奇偶的标记，各有一份可还原的面号。把两份号不同的面全部取出来，就是要翻的那一批。见 [`difference`](Lean/FourteenDetachSwap.lean#L102)。反向见 [`valid`](Lean/FourteenDetachSwap.lean#L90)。

如果还固定每点第一位，标记只能在同位边上出现。同一份第一位下，另一份标记可以实现，当且仅当它由上式产生，并且 $\partial A$ 上每条边的两个端点第一位都相同。因为只有这些位置改变标记状态，翻完后重新用[精确还原](mark-lift.md)即可。见 [`all_choices`](Lean/FourteenLeastMarkResult.lean#L114)。这个结论允许在四种整体改名之间选择。它没有断言任意指定的五圈完整颜色也会自动保留。

## 二　先只许删

某批面的边界全是标记时，反号会把这些标记全部删去，别处不动。反过来，只许删标记又要保持奇偶，所有合法删法都来自这样的面集。于是以下条件等价。

- 没有保持内点奇偶的严格更小子集。
- 任取一批面，若没有未标记内边穿出它，就根本没有内边穿出它。

见 [`iff_minimal`](Lean/FourteenDetachMinimal.lean#L80)。从任意一份标记都能取到这样的子集，见 [`trim`](Lean/FourteenDetachResult.lean#L69)。在归约场景中，整张面表连通，所以只跨未标记边也能从任一面走遍全图。Lean 以闭集形式写出这一结论，见 [`connected`](Lean/FourteenDetachResult.lean#L92)。

从原顶点看也是个熟悉的条件。若标记里有一条简单圈，就能整圈删去。若有一条两端都是圈点的简单路径，也能删去，因为中间的点各少两条，圈点不受奇偶限制。反之，一片非空森林的每棵非平凡树都至少有两个叶子，若整片可以删，叶子必须在五圈。因此删到极小后的标记在原图上是一片森林，每棵树至多含一个圈点。此段是图论解释，形式化采用上一段的集合判据。

## 三　再允许添一些，删一些

固定第一位，考虑所有可实现的标记，究竟怎样才算总数最少？对每个只穿过同位边的边界，都要有

$$
2\,|T\cap\partial A|\le |\partial A|.
$$

**这是充要条件。** 因为整批反号后条数的精确增量是

$$
|T'|-|T|=|\partial A|-2\,|T\cap\partial A|.
$$

每次可能的变化都已在第一节给出。见 [`cost`](Lean/FourteenLeastMarkCost.lean#L79)、[`exact`](Lean/FourteenLeastMarkResult.lean#L74)。任何一份已能补全的第一位都有这样的最少标记实现，并满足第二节的连通性，见 [`reduce`](Lean/FourteenLeastMarkResult.lean#L96)。

这里有三处限制。第一，半数界只检查能保持第一位的边界。第二，极小只禁止严格的子集，最少还比较互不包含的集合。第三，整批翻转不保证可以拆成[一系列相邻面交换](face-switch.md)。后者保持正正与负负邻接数，这里却可以在一次操作中真的减少它们。

删去标记后还能一次保住哪些边界选择，见[下一篇](shared-pairs.md)。

[三套同时取最少](three-masks.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
