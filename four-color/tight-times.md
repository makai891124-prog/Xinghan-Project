# 三层以后，下一个可能值至少是五

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [邻点分歧](nearby-splits.md) · [对半事件](equal-events.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

固定一个交替点 $x$ 及一个邻点 $y$。这篇加一项局部条件，在 $y$ 没有严格多数的层，恰好有两色各占一半。允许严格多数层还有其他少数读数。整个分组只有两份实现时，这项条件自动成立。

令 $F$ 为 $y$ 在十层里有分歧的次数，$K$ 为 $D$ 严格多数次数。结论是

$$
F=3\quad\Longleftrightarrow\quad K=2,\qquad F=3\ \text{或}\ F\ge5.
$$

三次分歧必定连续，模十计。见 [`gap`](Lean/FourteenHalfWindowResult.lean#L79)、[`tight`](Lean/FourteenHalfWindowResult.lean#L86)、[`event`](Lean/FourteenHalfWindowTripleOnly.lean#L76)。

## 一　对半会连续留在表里

一次分歧至少有一种非 $A$ 色恰占一半。无论它是 $D,B,C$ 中的哪一个，计数等式都能把它放回一条连续记录中。

| 层 | $j$ | $j+1$ | $j+2$ |
|---|---|---|---|
| 占一半的颜色 | $D$ | $B$ | $C$ |

有一色恰占一半时，其余每一色都不过半。因此这三层全有分歧。见 [`witness`](Lean/FourteenHalfWindowTriple.lean#L61)、[`following`](Lean/FourteenHalfWindowTriple.lean#L74)、[`covered`](Lean/FourteenHalfWindowTriple.lean#L81)。记录之间可以重叠。

## 二　分开两组时刻

在 $x$ 的 $AB$ 层和 $CD$ 层分别计分歧次数 $U,V$。每次 $AB$ 层的分歧，左右至少有一层 $CD$ 分歧。每次 $CD$ 分歧最多如此解释相邻的两个位置。于是

$$
U=5-2K,\qquad U\le 2V,\qquad F=U+V.
$$

见 [`step`](Lean/FourteenHalfWindowGap.lean#L69)、[`adjacent`](Lean/FourteenHalfWindowGap.lean#L82)、[`decomposition`](Lean/FourteenHalfWindowGap.lean#L58)。若 $K<2$，则 $U\ge3$，$V\ge2$，所以 $F\ge5$。这个界在此处只作下界使用。

## 三　为什么只剩一个中心时刻

若 $K=2$，五个 $AB$ 层里只有一个分歧，记它为 $t$，称为缺口。任何连续三层的记录都必须包含这个位置。它若从 $AB$ 层开始，就会同时遇到两个不同的 $AB$ 层，违反唯一性。因此所有记录都只能是同一个窗口

$$
t-1,\quad t,\quad t+1.
$$

见 [`hole_of_two`](Lean/FourteenHalfWindowUnique.lean#L81)、[`starts`](Lean/FourteenHalfWindowTripleOnly.lean#L55)、[`startB`](Lean/FourteenHalfWindowTripleOnly.lean#L67)、[`three`](Lean/FourteenHalfWindowResult.lean#L72)。我们把满足这里的对半条件且只有三次分歧的邻点简称为**三层邻点**。将一个三层邻点投到时刻 $t$，就在空间邻接和时间次序之间得到一张[保留邻接的映射](fan-five.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
