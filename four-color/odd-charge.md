# 任取一簇交替中心，十五的倍数容不下全盘的十

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [时间五圈](fan-five.md) · [总量十](two-defects.md) · [算例](fan-example.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

下文只把**每个邻点都是三层邻点的交替点**称为中心。可以取任意一簇这样的中心 $S$，也可以把它们全部取来。每个触及 $S$ 的面按原有方向和重数计入。记面数为 $n$，这些面的整数权之和为 $T$。

**有一个整数 $k$，使得**

$$
T=15k,\qquad k\equiv n\pmod 2,\qquad 5|k|\le n .
$$

因全盘的面权和为十，**即使取遍这样的中心，也必有一张权非零的面不经过其中任何一点**。这张面可以与某个中心共用邻点。没有要求它远离整簇。

## 一　怎样同时取多个邻域

交替点在每层都对半。三层邻点有两次 $D$ 严格多数。于是两个中心不可能相邻，也不可能同在一张三角面上。交替点又不能是读数确定的外圈顶点。见 [`inside`](Lean/FourteenFanWindingCenters.lean#L69)、[`apart`](Lean/FourteenFanWindingCenters.lean#L84)、[`free`](Lean/FourteenFanWindingCenters.lean#L97)。

把边权 $W$ 拆成两份。先只留下至少一个端点在 $S$ 中的边。它们全是内部边，反向权变号。面表相加时，这一份严格相消，见 [`cancel`](Lean/FourteenFanWindingRadial.lean#L84)、[`reduction`](Lean/FourteenFanWindingRadial.lean#L98)。每个入选面的三个顶点中，只有一个中心。剩下的贡献恰来自它的对边。两个中心哪怕共用一条对边，也仍按原表计入各次出现。

## 二　同一笔整数的两种量法

按[时间五圈](fan-five.md)，每条对边贡献 $+3$ 或 $-3$。令 $P$ 为取 $+3$ 的出现次数，于是

$$
T=3(P-(n-P))=3(2P-n).
$$

另一方面，**整张三角面**的权只有 $0,+5,-5$。所以 $5$ 整除 $T$，继而整除 $2P-n$。取 $k=(2P-n)/5$ 即得开头的三个结论。见 [`opposite`](Lean/FourteenFanWindingAcross.lean#L62)、[`sweep`](Lean/FourteenFanWindingAcross.lean#L92)、[`fifths`](Lean/FourteenFanWindingLaw.lean#L62)、[`law`](Lean/FourteenFanWindingLaw.lean#L75)。

| 面数条件 | 一定成立 |
|---|---|
| 奇数 | 至少五次出现，总量非零 |
| 奇数且小于十五 | 总量为 $+15$ 或 $-15$ |
| 恰为五 | 所有对边同号 |
| 偶数且小于十 | 两种符号等多，总量零 |

见 [`odd`](Lean/FourteenFanWindingLaw.lean#L86)、[`five`](Lean/FourteenFanWindingLaw.lean#L99)、[`even`](Lean/FourteenFanWindingLaw.lean#L93)。面数是表中出现次数，不需要先证明邻域的边界是一条简单闭曲线。

## 三　剩余区域有一笔精确的差额

设没有触及 $S$ 的面中，权为 $+5,-5$ 的次数分别为 $p,q$。全盘总量十给出

$$
p-q=2-3k .
$$

右端永远不会是零。见 [`residual`](Lean/FourteenFanWindingResult.lean#L81)、[`elsewhere`](Lean/FourteenFanWindingResult.lean#L88)、[`all_centers`](Lean/FourteenFanWindingResult.lean#L106)。这里同时用到了两个不同尺度的整数。只看模五，所有面都为零。只看奇偶，又看不到三的倍数。

对一个中心，还能把 $k$ 读成[每个时间切口都相等的有向次数](same-turn.md)。[十六点盘](fan-example.md)里确实能出现 $k=-1$ 和 $p-q=5$，所以这笔余额本身不产生矛盾。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
