# 同一个第三点容不下两个自由分量

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [六种双色路](six-paths.md) · [两份实现](two-samples.md) · [外沿的相对方向](relative-phase.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

仍在同一层、同一份着色中讨论。约定**自由**表示该双色分量完全不接触五圈 $Y$。允许它碰到第三点 $Z$。以下的席位都按当层读。

设整组恰有两份实现，并且存在交替点。由[一位定整图](two-samples.md)，每个 $AC,AD,BC,BD$ 分量都得碰到 $Y$ 或 $Z$。若它不碰 $Y$，可以换色后再检查它碰到了哪些 $Z$。

| 色对 | 自由分量的必要条件 |
|---|---|
| $AC$ | 不可能，有路到五圈 |
| $AD$ | 不可能，有路到五圈 |
| $BC$ | 一定包含 $Z_4$ |
| $BD$ | 一定包含 $Z_2$ |

第一、二行见 [`axes`](Lean/FourteenAllPinsResult.lean#L34)、[`zero`](Lean/FourteenAllPinsResult.lean#L45)。第三、四行是[换色前后的两种许可色](six-paths.md)与 [`only`](Lean/FourteenLastPortOnly.lean#L40)、[`classify`](Lean/FourteenLastPortOnly.lean#L51) 的合用。$BC$ 与 $BD$ 各自的唯一可用位置见 [`bc`](Lean/FourteenLastPortOnly.lean#L36) 和 [`bd`](Lean/FourteenLastPortOnly.lean#L38)。

## 一　“至多一个”中的量词

在这同一份着色里，若有两个自由的 $BC$ 点，它们各有一条路到 $Z_4$。接起来就得到了两点之间的 $BC$ 路。所以它们必属同一分量。$BD$ 的证明完全相同。见 [`unique`](Lean/FourteenLastPortOnly.lean#L58)。这允许另一份实现上的分量成员发生改变，也允许这份实现根本没有这样的分量。

若同一份实现中确实有两个不同的自由 $BC$ 分量，或者两个不同的自由 $BD$ 分量，在有交替点的前提下便有 $N\ge4$。见 [`bound`](Lean/FourteenLastPortOnly.lean#L66)。判别“不同”需要两点同属该色对且之间没有该色对的路，不能用两条路径画在不同位置替代。

## 二　唯一位置也会封闭

再假设整盘无出口。若 $Z_4$ 与其余第三点中的任何一个相邻，换色时这两个点的方向必须同步。$BC$ 却只能改变 $Z_4$ 的方向，所以连一个自由 $BC$ 分量也不允许。$Z_2$ 对 $BD$ 同理。见 [`shut`](Lean/FourteenLastPortResult.lean#L37)。

用[互补森林对偶](complement-forest.md)反推，第一种接触让 $AD$ 子图变成森林，第二种接触让 $AC$ 子图变成森林。见 [`forests`](Lean/FourteenLastPortResult.lean#L61)。这是在下文[另两片森林](path-pair.md)基础上增加的限制，仍需有交替点且分组大小为二。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
