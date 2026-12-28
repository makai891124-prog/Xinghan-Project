# 让实际三角面同时约束原点

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [沿边回返](walking-closure.md) · [几何积分](origin-integral.md) · [高维乘积](frame-product.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

把相邻区域记成图上的相邻顶点。这里的三角面是在这张图的面表上取的，三个顶点代表三个区域。不要把它同原地图上的三角形国界混成一件事。

先不放颜色。只在每条有向边上标出原点位置，允许左移、居中、右移。反向读同一条边，左右互换。观察一张三角面，沿一个方向走完三条边。三个增量都在 $\{-1,1,2\}$ 中。要想总和被四整除，可以怎么选？

## 奇偶先决定一次，方向再决定一次

增量为奇数的项必须有偶数个。三次全是 $2$ 的和为 $6$，不合要求，于是正好两项为奇数，一项为 $2$。两项奇数异号时总和为 $2$，也不合要求。同为 $-1$ 时总和为零，同为 $1$ 时总和为四。

所以规则正好是

**每一面恰有一条边居中。另两条边，沿这张面走时同为左移，或同为右移。**

见 [`exactly`](Lean/FourteenLocalPositionFace.lean#L44)、[`three`](Lean/FourteenLocalPositionFace.lean#L71)。用反方向走这张面，左右同时交换，结论不受影响。知道两处同向偏移，就能强制第三处居中，见 [`pinned`](Lean/FourteenLocalPositionFace.lean#L81)。这里的两个“同向”都是相对于各边沿面行走的方向。

## 从局部回到所有闭路

只对一张随意删过面的表做这一步会出错。项目中的[实际场景](Lean/ThirteenCompletionScene.lean#L45)带有去心圆盘、五个轮缘点、实面表及其相容条件。给这种场景一组位置，逐边检验正反，再检验圆盘中每张实面和补回轮心的五张扇形面，恰好等价于检验全图所有闭合游走。

证明先在去心圆盘上使用[面表的势函数定理](Lean/FourteenGaugePeel.lean#L74)，得到 $w$。若去掉的中心是 $v$，轮缘点依次为 $y_i$，则每张扇形面的条件告诉我们

$$
w(y_i)-h(v,y_i)\equiv w(y_{i+1})-h(v,y_{i+1})\pmod 4.
$$

因此给中心指定其中任一个值，五条辐条就在同一个势函数里。见 [`constant`](Lean/FourteenOriginDiskCenter.lean#L46)、[`extend`](Lean/FourteenOriginDiskCenter.lean#L71)、[`on_map`](Lean/FourteenOriginDiskResult.lean#L31)。反向只须沿每条边来回一次、沿各张面走一次。见 [`necessary`](Lean/FourteenOriginDiskResult.lean#L36)。最后将整除改写成原点位置，得到 [`test`](Lean/FourteenLocalPositionResult.lean#L43)、[`loops`](Lean/FourteenLocalPositionResult.lean#L62)。

## 现在可以怎样表述剩下的工作

在[原有的出口归约](Lean/ThirteenCompletionResult.lean#L55)下，以下存在性命题与项目的一般四色命题等价，见 [`four_iff`](Lean/FourteenLocalPositionResult.lean#L66)。

> 在每一份符合场景条件的图和面表上，可以为每条边选一个位置，反向配对，并使每张面同时满足“一次居中，两次同向”。

这给下一步留下两个耦合的选择。相邻两张面共用一边。若这条边居中，两面都用掉了自己的居中名额。若它偏移，按一致的面定向沿两面读这条边，两个偏移方向刚好相反。沿一串不居中的边走回开始的面，会不会要求同一面同时左移和右移？怎样挑居中边才能使这样的冲突全都消失？局部检验已证明，普遍存在性仍未证明。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
