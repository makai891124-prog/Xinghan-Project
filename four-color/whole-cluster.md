# 一簇能自由翻动，究竟多出多少份实现

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [边界的独立性](outer-classes.md) · [五点实验](paired-rim.html) · [边界计权](boundary-weight.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

对固定的 $T$，把五个边界位置按“全核都分不开”分簇。记

| 记号 | 怎样数 |
|---|---|
| $d$ | 除零号点所在的一簇外，还有几簇 |
| $h$ | 只含一个边界位置的簇有几个 |
| $c$ | 五个位置读数全同的核向量有多少，包含两种共同读数 |
| $k$ | 全部核向量的个数 |
| $b$ | 五处呈四比一的核向量的个数 |

两条公式就能把簇与计数连起来。

$$
k=2^d c,\qquad b=h c .
$$

## 一　为什么多出一个二倍

固定零号点作参照，依次要求名单中各处都和它同值。每次只加一个位置。如果遇到已读过的簇，这次要求自动满足，计数不变。若是一个新簇，[边界扩张定理](outer-classes.md)允许选出一份核向量，恰在新簇读一，在已经读过的簇读零。

拿这份向量平移所有旧报告，原有要求不变，新来的位置与参照点之间的同异恰好翻转。两次平移回到原位。因此新要求让剩下的报告精确减半。所有要求加完剩下 $c$，原来就有 $2^dc$。见 [`fresh`](Lean/FourteenRimRankFresh.lean#L108)、[`reuse`](Lean/FourteenRimRankFresh.lean#L119)、[`double`](Lean/FourteenRimRankCount.lean#L120)、[`exact`](Lean/FourteenRimRankResult.lean#L120)。

这也是对最初关于维度和幂次的一次具体回答。指数数的是能逐次独立翻动的相对位。即便都在同一个二维盘上，换一批面就可能读到不同的指数。

## 二　为什么四比一只数单点簇

若某个位置能独自异号，和它相同的簇里不可能有第二个边界位置。反之若它单独成簇，可以挑出一份只在这处亮起的报告。用它平移，五处全同与此处独异一一对应。每个单点簇都给 $c$ 份实现，五种少数位置彼此不重叠。见 [`necessary`](Lean/FourteenSingleSeatSeat.lean#L99)、[`unit`](Lean/FourteenSingleSeatWeight.lean#L85)、[`seats`](Lean/FourteenSingleSeatSplit.lean#L73)、[`exact`](Lean/FourteenSingleSeatResult.lean#L76)。全零向量至少给 $c$ 一份，所以 $b>0$ 当且仅当有单点簇，见 [`positive`](Lean/FourteenSingleSeatWeight.lean#L102)、[`disk`](Lean/FourteenSingleSeatResult.lean#L100)。

## 三　两把尺的局部差别

令 $t$ 为十对中恒同的对数。[原来按平方读数计权](boundary-weight.md)时，全同、四比一、三比二各贡献 $24,8,0$ 给 $R^2-1$。逐项得到

$$
(2+t)k=4b+12c=4(h+3)c.
$$

见 [`adjusted`](Lean/FourteenBoundaryMassFactors.lean#L91)、[`factors`](Lean/FourteenBoundaryMassFactors.lean#L100)。因此 $(2+t)2^d=4(h+3)$。同一批面上，三种读数 $t,h,d$ 都在数不同的东西，却必须满足这个恒等式。这里的 $c$ 并没有被单独从一份边界外观中猜出来。所有内部实现的重数，都保留在它里面。

[补表为什么恰好保住同一个因子](paired-terms.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
