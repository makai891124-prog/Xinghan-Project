# 同一张三角面、同一份实现里的六种双色路

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [两种方向](two-orientations.md) · [五位邻接](relative-phase.md) · [两条路的共同终点](twin-roots.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

在[三点联合表](three-readings.md)的中间层，任取一份实际着色。对任意两种不同的颜色，三角面 $xyz$ 至少有一个点用到了其中一种颜色。任选这样的点，从它出发只沿这两种颜色走。

**这条双色分量必须接触五圈 $Y$ 或边界第三点 $Z$。** 六对颜色在同一份实现上同时满足这个条件。六个起点可以重复，路径也不要求内部不交。

## 一　用换色检测连通性

若某个分量不触及这十个位置，交换它的两色。因为取的是整个双色连通分量，跨出分量的边另一端用的是别的颜色，换色后仍然合法。外圈、五位和有限支撑也保持不变。见 [`restore`](Lean/FourteenColorPatchAlter.lean#L37)、[`alter`](Lean/FourteenColorPatchAlter.lean#L68)。但起点属于三角面，交换改变了它的颜色，违反[两行刚性](two-orientations.md)。

从三角面上的任一合格起点出发都能应用这条论证。见 [`reach`](Lean/FourteenSixRootsAll.lean#L41)、[`choose`](Lean/FourteenSixRootsAll.lean#L55)。以下下标取这一层的相对席位。

## 二　哪几个第三点真能代替五圈

若分量不触及 $Y$，交换以后仍是同一外圈下的合法实现。被换色的每个 $Z_j$ 都必须能够在交换前后使用这两色。这把问题压缩到[五位表](five-phases.md)同一行的两个可能颜色。

| 所走的两色 | 若一直不能接到 $Y$，可以触及的 $Z$ |
|---|---|
| $AC$ | 无 |
| $AD$ | 无 |
| $AB$ | $Z_3$ |
| $BC$ | $Z_4$ |
| $BD$ | $Z_2$ |
| $CD$ | $Z_0,Z_1$ |

见 [`flipped`](Lean/FourteenColorPatchPort.lean#L54)、[`ports`](Lean/FourteenColorPatchResult.lean#L64)。因此 $AC,AD$ 一定接到 $Y$，见 [`two`](Lean/FourteenSixRootsDirect.lean#L33)。

## 三　第三点之间若有边

再假定整盘无出口。沿任意一条 $Z_jZ_k$ 的边，两份合法实现的方向变化必须同步。若双色分量不碰 $Y$，它触及的席位就必须对这些边封闭。也就是说，触及一席便要带走它的所有相邻席位。见 [`upgrade`](Lean/FourteenColorPatchResult.lean#L35)、[`six`](Lean/FourteenSixRootsAll.lean#L69)。

例如 $Z_3$ 只要与另一个第三点相邻，$AB$ 也必须接到 $Y$。对 $CD$，只有 $Z_0 Z_1$ 这条边还不够，需要看二者能否沿第三点的边走出这两个席位。一般的直接邻接判据见 [`direct`](Lean/FourteenColorPatchResult.lean#L56)、[`direct`](Lean/FourteenSixRootsDirect.lean#L47)。这里保留每一条实际的边，没有假设第三点自成一圈。

一条路线能走到哪一个外圈位置是更细的问题。加入前后两层之后，$AC,AD$ 的[同根关系](twin-roots.md)完全由中间层的方向决定。

[从三角面到全图](last-port.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
