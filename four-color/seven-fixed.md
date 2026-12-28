# 从多数到全体，三个时间窗口怎样拼成一整行

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [三点联合表](three-readings.md) · [例子里的五行](fan-example.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

假定整盘无出口。取[相邻的两个时间缺口](twin-roots.md)，分别属于 $y,z$，位置为 $i,i+2$。共有的交替点是 $x$。在中间层已经知道 $y$ 用 $A,C$，$z$ 用 $A,D$。现在还可以确定

$$
M_{i+2}(y,D)=N,\qquad M_i(z,C)=N .
$$

见 [`ends`](Lean/FourteenSolidTimesFull.lean#L50)。原来仅知这两格是严格多数。现在每份实现都得取这一色，$N$ 可以大于二。

## 一　位的传递

在第 $i$ 层任取一份实现，选一份共享报告的第 $i+1$ 层前驱。中间层 $z$ 的第二位总是零，故第 $i$ 层 $z$ 的第一位为零。它只能用 $A,C$。同时 $x,y$ 在第 $i$ 层只能取 $A,B$，而且互相相邻，已经占满这两个颜色。$z$ 同时邻接二者，故只能取 $C$。

在第 $i+2$ 层任取一份实现，交接到中间层。中间层 $y$ 的第一位总是零，故第 $i+2$ 层 $y$ 的第二位为零。它只能用 $A,D$。此层 $x,z$ 已经占满 $A,B$，所以 $y$ 必取 $D$。逐份实现的论证见 [`at_left`](Lean/FourteenSolidTimesBoth.lean#L47)、[`at_right`](Lean/FourteenSolidTimesBoth.lean#L59)，回到分组计数见 [`full`](Lean/FourteenSolidTimesFull.lean#L35)。

## 二　同一邻点在两侧都有相邻缺口

若还有邻点 $u$，它的缺口在 $i-2$，并且 $u$ 与 $y$ 之间有边，就可以把上一步各用一次。$y$ 在 $i+2$ 确定取 $D$，在 $i-2$ 确定取 $C$。按 $D,B,C$ 的三层等量传递，已经确定两段连续的三层。在两段之间，$i+5$ 的 $B,C$ 被前一段排除，$D$ 被后一段排除，所以只有 $A$。见 [`propagate`](Lean/FourteenSolidTimesFull.lean#L69)、[`spare`](Lean/FourteenSolidTimesResult.lean#L37)、[`two`](Lean/FourteenSolidTimesResult.lean#L53)。

| 距 $y$ 的缺口 | $-1$ | $0$ | $1$ | $2$ | $3$ | $4$ | $5$ | $6$ | $7$ | $8$ |
|---|---|---|---|---|---|---|---|---|---|---|
| 全组读数 | $AD$ | $AB$ | $AC$ | $D$ | $B$ | $C$ | $A$ | $D$ | $B$ | $C$ |

双字母各占一半，单字母占全体。与[十六点盘](fan-example.md)的表逐行平移即可核对。

这里需要的是同一个物理点 $y$ 两侧都有这些邻接。若不同对边上的同一时间标号由不同物理点占用，[每个切口有经过](same-turn.md)本身还不保证两段属于同一个 $y$。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
