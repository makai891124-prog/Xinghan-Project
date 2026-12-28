# 能让四处取同值的内部实现，至少有多少

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [逐表的四项等式](two-reports.md) · [五处至少三处](weak-sides.md) · [真实起点](open-orbit.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

下表数[合格的一位报告](weak-sides.md)。在这一页里 $A_i,D_i,S_i$ 都指**实现数**，外圈位置从零起算。

| 记号 | 读一的位置 |
|---|---|
| $A_i$ | $i,i+1$ |
| $D_i$ | $i-1,i+1$ |
| $S_i$ | 只有 $i$ |
| $Z$ | 全部读零，没有一处读一 |

图内整体反向得到双射，所以补表的实现数相同，见 [`equal`](Lean/FourteenTwinNumbersCounts.lean#L139)。计数均为非负整数，在项目的归约场景下每个 $A_i,D_i$ 都严格为正，见 [`nonneg`](Lean/FourteenTwinNumbersCounts.lean#L122)、[`adjacent_positive`](Lean/FourteenTwinNumbersResult.lean#L110)、[`diagonal_positive`](Lean/FourteenTwinNumbersResult.lean#L117)。

## 一　相邻两份

先取 $00011,10001$。把[四项式](two-reports.md)的四项都列出。

| 两份同时翻哪一位 | 第一份 | 第二份 | 有序对数 |
|---|---|---|---|
| 都不翻 | 00011 | 10001 | $A_3 A_4$ |
| 只翻 0 | 10011 | 00001 | $A_1 S_4$ |
| 只翻 4 | 00010 | 10000 | $S_3 S_0$ |
| 两处都翻 | 10010 | 00000 | $D_4 Z$ |

第一项和最后一项相加恰好等于中间两项之和

$$
A_3 A_4+D_4 Z=A_1 S_4+S_3 S_0 .
$$

这比只把起点注入两类结果多了校正项 $D_4 Z$，见 [`pair_formula`](Lean/FourteenTwinNumbersPair.lean#L125)。具体地，若位置 $4$ 没法单独取一，$S_3 S_0$ 至少为 $A_3 A_4$，见 [`lower`](Lean/FourteenTwinNumbersResult.lean#L129)、[`when_missing`](Lean/FourteenTwinNumbersResult.lean#L140)。在任意一处重新起读，仍可用同一个等式。这里换的是编号，不要求图本身有旋转对称。

## 二　保持异同，换掉共同的读数

再取 $11000,01010$。两份在外圈的异同仍为 $10010$。于是

$$
A_0 D_2+D_0 S_2=S_1 D_3+A_2 D_1 .
$$

见 [`mixed_formula`](Lean/FourteenTwinNumbersMixed.lean#L110)。这是同一份异同信息对另一组内部计数施加的限制。

## 三　把全零也算进去的理由

若要求能再补一个坐标使每条边异色，全零外观无解，因为五条边无法交替走完一圈。在本页的三角形条件下，外圈全零却可以通过，例如五环加一个内点，让内点读一。这里若提前把 $Z$ 略掉，就把两个层次混在了一起。

[十九点构造](weak-gap.md)说明为什么同步换向的原证明不能直接给出完整着色的乘积式。要看真实着色，可以换一种接合方式，要求相邻两份报告本身拼成两位，见[一对如何逼出下一份](open-orbit.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
