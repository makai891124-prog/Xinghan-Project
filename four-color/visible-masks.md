# 能从可见顶点认出完整的控制分量吗

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [整数剥面](integer-disc.md) · [着色延拓与十时刻](table-core.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

把一张图缩到最短面表能看到的部分，有两个不同的问题。

1. 表外有很多种颜色时，表内两种分组是否还能保证双重复用？
2. 如果原图恰有三种分组，表内恰巧也有三种，我们看见的控制位还是原来那个吗？

**第一问肯定。第二问在三块且无双重复用的反设下也肯定，精确说法是表内控制分量等于原图控制分量的可见部分。** 我们并不能仅凭这张表列出所有表外顶点。

## 一　把两块条件只放在能观察的地方

沿用 [Panel](Lean/ThirteenPanel.lean) 的平面轮、有限支撑和指定底色。五圈依次为 $A,B,A,C,D$，一个顶点的分组是它属于 AD 或 BC。所有合法着色都遵守同一边界及固定条件。取最短面表 $F$，令 $S$ 是所有出现在 $F$ 中的点。

[`visibleTwo`](Lean/ThirteenObservedTwo.lean#L55) 要求存在两份分组函数，使得对每一份合法着色，它在整个 $S$ 上的分组与其中一份相符。选择可以依着色改变，不能依顶点改变。对 $S$ 以外的分组不加数量限制。

将一份着色投影到 $S$，其余孤立点统一放一份固定背景。[`focus_legal`](Lean/ThirteenObservedPanel.lean#L62) 证明原图合法着色投影后合法。利用表外连通分量接触的所有可见点彼此相邻，[`focus_onto`](Lean/ThirteenObservedOnto.lean#L55) 把任意表内合法着色延拓到原图，并保持固定点。故表内确实至多两块。应用[两块定理](two-halvings.md)，再按[延拓等价](table-core.md)回到整图，得到 [`visible_double`](Lean/ThirteenObservedTwo.lean#L59)。不要求每份投影的原像数量相同。

## 二　三种分组不会丢掉一种

假设原图恰有 $P,Q,R$ 三块且无双重复用。若 $P,Q$ 在 $S$ 上分组完全相同，表内便只剩至多两块，矛盾。[`visible_difference`](Lean/ThirteenObservedTrio.lean#L55) 给出一处可见差异。对三对都成立。

所以知道一份合法着色在整个 $S$ 上的分组，就能认出它属于哪一块。[`focus_cell`](Lean/ThirteenFibreOnto.lean#L59) 和 [`row_onto`](Lean/ThirteenFibreOnto.lean#L69) 把这句话加强到每一块单独满射。每一份表内实现都有一份同块的原图实现。若只知道三张图在原图上彼此不同，这一步不能省略。

在表内使用[整数剥面](integer-disc.md)和[邻点连通](hidden-paths.md)，[`disc_projection`](Lean/ThirteenObservedResult.lean#L55) 得到三块的 BC 控制、交点及一系列入口限制。表内的结论在表内使用。要把它们搬回原图，还要核对时间和顶点身份。

## 三　用五步去向恢复同一自由位

原图的大块记作 $P$。$Q,R$ 的每一行五步后都回到 $P$，也都由 $P$ 的一行给出。投影与这一步相容，见 [`focus_half_eq`](Lean/ThirteenFibreLeads.lean#L65)、[`focus_leads`](Lean/ThirteenFibreLeads.lean#L73)。每个小块的表内行又能逐一提回原图，故表内仍有上述关系。若表内把 $Q$ 认作大块，一份 $R$ 的表内实现五步后就要同时属于 $P,Q$，与它们在表内可区分冲突。另一种次序同理。见 [`focus_pass`](Lean/ThirteenFibrePass.lean#L59)、[`pass_unique`](Lean/ThirteenFibrePass.lean#L73)、[`focus_disc`](Lean/ThirteenFibreDisc.lean#L67)。

接下来只看大块。若一份实现 $\sigma$ 五步后去 $Q$ 当且仅当 $\sigma_j=b$，就说 $j$ 控制这个去向。对任一属于 $j$ 的点 $u$，取两份独立选择的实现 $\sigma,\tau$。它们在 $u$ 上初始颜色相同，当且仅当两者五步去向相同。

反过来，只要在 $u$ 上颜色相同总能推出去向相同，就能认出 $u$ 属于 $j$。只翻 $j$ 时去向必变。若 $u$ 不在该分量中，它的颜色本会不变。这就是 [`byBit.read`](Lean/ThirteenFibreControl.lean#L59) 与 [`byBit.detect`](Lean/ThirteenFibreControl.lean#L65)。

将两份实现同时投下或同时提回，应用这个判据。设 $J$ 是原图的控制分量，$J_S$ 是表内控制分量，就得到

$$
J_S=J\cap S .
$$

[`focus_control`](Lean/ThirteenFibreControl.lean#L74) 证明集合相等，[`focus_value`](Lean/ThirteenFibreRow.lean#L73)、[`focus_label`](Lean/ThirteenFibreStar.lean#L72) 证明在同底色约定下方向值和指向 $Q$ 的标号也相同。[`focus_star`](Lean/ThirteenFibreStar.lean#L59) 进一步给出**同一面表上按顺序选出的触面列表相等**。这一结论逐位置成立，未对重复端点去重。

## 四　哪些结论能在原图上使用

* [`large_on`](Lean/ThirteenFibreLarge.lean#L64) 说明在每张最短表上，原控制分量是 BC，至少接触十四个面。每个可见控制点还能沿一条或两条实边与另外两个可见控制点连成一组。
* [`control_original`](Lean/ThirteenFibreClock.lean#L59)、[`three_persistent`](Lean/ThirteenFibreOriginal.lean#L71) 把四相读数、十步翻向和两小块的交换留在原图。这里使用给定的五圈有向面表，不再另设原图的三角形生成条件。
* [`few_double`](Lean/ThirteenFibreResult.lean#L65) 给出出口。若对三个块中每一个符合外侧 BC 和十步全翻条件的自由位，在一张最短表上或只看得见至多两个点，或至多触及十三个面，就有双重复用。只限制原图每个候选分量至多两点时，见 [`small_surface`](Lean/ThirteenFibreResult.lean#L79)。

十四面数的是含一名或两名控制点的面，十二项问题中的对边只记一名。已知 $J_S=J\cap S$ 也只直接比较了同一张表上的两种读法。要比较不同面表，还需额外论证。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)

[跨表比较](compare-tables.md)进一步把任意标记的对边次数、同三个点和十四面下界带回每张同边界原表。
