# 不逐条追踪阻挡路，能否知道它们能不能全被切断？

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [相对开关](relative-fields.md) · [一张会改道的图](moving-path.md) · [动手试](moving-path.html) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

固定五圈 $P,Q,R,S,T$ 上的标准颜色 $A,B,A,C,D$ 和每个顶点的第一位。允许第二位在图内作**所有合法重填**。要知道能否有一次使 $Q$ 到 $T$ 的 $BD$ 路全部消失，可以只在原始着色上检查一个集合。

## 一　一处接触提出什么要求

取任意顶点集合 $H$，使 $Q\in H,T\notin H$。不要求 $H$ 连通。两端分别在内外的边构成这个割。只看其中第一位不同的边，称为待检边。它们归属[上一节的簇对](relative-fields.md)。

| 待检边在原着色中的两色 | 第二位 | 要使重填后两端第二位相同 |
| --- | --- | --- |
| $AC$ 或 $BD$ | 不同 | 要求该簇对开关打开 |
| $AB$ 或 $CD$ | 相同 | 要求该簇对开关关闭 |

如果一条割边第一位相同，它本来就不可能是 $BD$ 边。若所有待检边重填后第二位相同，也没有一条能是 $BD$。所以 $Q$ 再也无法沿 $BD$ 到达 $T$。

## 二　只查两种冲突

1. **碰到圈边的决定。** 一处待检边要求打开，所属簇对却在五条圈边中也有接触，那里必须关闭。
2. **同一簇对要求相反。** 一处待检边要求打开，另一处要求关闭，二者接在相同的两簇之间。两条边不必共点。

如果都没有，打开所有要求打开的簇对，其余一律关上即可。这是按包含关系最小的满足方案。见 [`least`](Lean/FourteenSilentCutDemand.lean#L57)、[`consistent`](Lean/FourteenSilentCutDemand.lean#L62) 和 [`conflict`](Lean/FourteenSilentCutResult.lean#L39)。再将方案积分为实际着色，见 [`solve`](Lean/FourteenSilentCutSolve.lean#L45)。这里同时满足了所有待检边，没有为每条路各挑一份着色。

## 三　必要性从哪里来

原先的问题只要求消掉 $BD$ 路，我们却要求割上的 $AC$ 边也消失。这样会不会过强？

假如已有一份固定第一位与边界的合法重填，$Q$ 到不了 $T$。直接取重填后 $Q$ 的整个 $BD$ 连通分量作 $H$。割上不可能有 $BD$ 边，否则另一端也应进来。割上也不可能有 $AC$ 边，因为在 $H$ 内的那一端只能是 $B$ 或 $D$。所以每条待检边的第二位都相同。把重填还原成相对开关，就能看出两种冲突都不会出现。见 [`reachable`](Lean/FourteenSilentCutCriterion.lean#L53) 和 [`necessary`](Lean/FourteenSilentCutSolve.lean#L52)。

**精确结论**　存在一份固定第一位和五圈的合法重填使 $BD$ 断开，当且仅当存在一个把 $Q,T$ 分开的割同时避开两种冲突。见 [`criterion`](Lean/FourteenSilentCutCriterion.lean#L65)。等价地，每份重填都受阻，当且仅当每个这样的割都能给出至少一种冲突，见 [`all_cuts`](Lean/FourteenSilentCutResult.lean#L56)。

## 四　它与四色问题的距离

找到一个无冲突的割，便足以通过换色取得五邻点的双复用，见 [`wins`](Lean/FourteenSilentCutResult.lean#L63)。若没有出口，任一这样的割都给出真实的冲突见证，见 [`witnesses`](Lean/FourteenSilentCutResult.lean#L71)。

定理没有断言每一份固定的第一位都能做到，也没有提供一个快速挑选合适集合的算法。事实上，[九个顶点就能挡住这个过强的期望](moving-path.md)。这些冲突允许不同重填通过不同的路受阻，即使从来没有一条大家共用的路。要再向前，必须允许更换投影、内部第一位或边界起点，追踪冲突是否仍在原来的位置成立。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
