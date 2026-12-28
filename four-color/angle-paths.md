# 不用先给顶点赋值，沿角就能读出等价类

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [观测导读](valuation-atlas.md) · [角的交换](corner-labels.md) · [计数证明](angle-count.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

我们在[五个位置上分簇](outer-classes.md)的时候，把两处是否相同交给了全体允许的标价来回答。今天把这件事倒过来做。先在一张没有数字的图上画线。两处能沿线互通，恰好等价于在全体允许的标价里都相同。

## 一　从哪里出发

沿用项目中的五边界三角盘。用 $T$ 记选择的一批面，同一条边出现两次就成对消去。把剩下的边记为 $D$。它是个每点度数都为偶数的边集。写 $K_D$ 表示所有这样的顶点报告 $p$，即在每一点沿 $D$ 数出去，通向读一处的边数为偶。消边前后对这件事的判断相同，见 [`from_faces`](Lean/FourteenCornerPathRim.lean#L96)。

把面按相容的方向绕行。给每一条有向边 $xy$ 标记出发格 $F_{xy}$ 和到达格 $L_{xy}$。沿反向的格子另记。另给每个点留一个本位 $B_x$。

| 在何处 | 连通规则 |
|---|---|
| 依次读到面上的 $x,y,z$ | $L_{xy}$ 连 $F_{yz}$ |
| $xy$ 没有在面表中沿此方向出现 | $F_{xy}$ 连 $B_x$，$L_{xy}$ 连 $B_y$ |
| 边在 $D$ 中 | $F_{xy}$ 连 $F_{yx}$，$L_{xy}$ 连 $L_{yx}$ |
| 边不在 $D$ 中 | $F_{xy}$ 连 $L_{yx}$，$L_{xy}$ 连 $F_{yx}$ |

最后两行可以想成过边时交换端点，或者留在同一个端点。每条线都可以往返。用 $\sim$ 表示经过有限次上述连接能到达。Lean 里 [joined](Lean/FourteenCornerPathBasic.lean) 由规则和自反、对称、传递生成。即使类型容许给非边也写下格子，两面都缺席的格子只会回到各自的端点。计数时只收真的边上出现的类。

## 二　等价如何被证明

在五个外点上有

$$
B_x\sim B_y \quad\Longleftrightarrow\quad \forall p\in K_D,\ p(x)=p(y).
$$

从左到右，把每份核报告写成遵循接合规则的角读数。沿线传递就够了。反过来，如果走不到，让从 $B_x$ 能到的格子全读一，其余全读零。所有接合仍成立。这一整份角读数能还原成一份核报告，外面恰好读到这五个本位值，因而在 $x,y$ 上读出不同。见 [`transport`](Lean/FourteenCornerPathRim.lean#L75)、[`boundary`](Lean/FourteenCornerPathRim.lean#L82)。

还可以同时指定五个读数。其充分必要条件只有一项，同类同值，见 [`independent`](Lean/FourteenCornerPathResult.lean#L99)。特别地，某处能独自亮起，当且仅当从该处本位到不了其余四处本位，见 [`identifies`](Lean/FourteenCornerPathResult.lean#L89)。

注意“外点”这一限制。一个内部点的本位未必出现在任何实际的角上。要数清内部自由度，需要[另一个唯一性论证](angle-count.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
