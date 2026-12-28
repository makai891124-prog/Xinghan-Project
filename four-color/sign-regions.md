# 把同号面并成簇，只需检查哪些区域

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [边上两张表](one-edge.md) · [所有区域的判据](face-cuts.md) · [整批反号](trim-marks.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

给定标记 $T$，满足[内点奇偶](mark-lift.md)。选五圈上的一个位置 $i$。朝向按原面表，把沿圈从 $i$ 出发的那条边贴着的面定为正。跨标记边同号，跨其余内边异号。正负面各记 $Q_f=2,-2$。输入表 $B$ 在挨着 $i$ 的两条圈边取一，其余圈边取零。

现在先试填一张有向表 $U^0$。圈边照抄输入，内边两侧同号写零，异号就按正面方向写正一，在负面方向写负一。每张面只报一个余数

$$
d_f=Q_f-\sum_{xy\in\partial f}U^0_{xy}.
$$

这里取普通整数差，没有取模。若一张正面有 $k$ 条边已经被标记或被圈边零值占用，就有 $d_f=k-1$。一张没有碰到输入的负面有 $d_f=1-k$。尚未占用的正面报负一，负面报正一。若出现重复占用或者输入贴错了负面，仍按原式算。

**对固定的 $T,i$，能补出要求的零边表，当且仅当**

- 全表 $\sum_f d_f=0$。
- 任取一批面 $A$，只要每条内割边都从里面的正面通向外面的负面，就有 $\sum_{f\in A}d_f\le 0$。

见 [`exact`](Lean/FourteenFeasibilityResult.lean#L67)。这类区域不能切开任何同号邻接，所以先把同号相连的面并成簇，各簇报一个整数和即可。取一簇负面时，必须同时取下所有相邻的正面簇。任意两批合格区域的交与并仍合格，见 [`lattice`](Lean/FourteenTopCutResult.lean#L85)。相接身份仍须保留。两个整数和相同的簇，邻居可以不同。

## 一　为什么其他区域不用查

沿用[原来的割条件](face-cuts.md)。$M(A)$ 是逐面整数和的总和，$b(A)$ 是收到的外圈输入，$c(A)$ 是内割边数。记超额为

$$
E(A)=M(A)-b(A)-c(A).
$$

全表净请求为零时，只需排除 $E(A)>0$。取一批超额最大的面，见 [`exists_best`](Lean/FourteenTopCutMaximum.lean#L94)。假设外侧紧邻的一张面 $f$ 是正面。把它加进来。

这张面有一条边已经贴着选区，原来算一条割边，加入后消失。剩下两条边每条最多多出一单位割容量或一个输入。所以 $b+c$ 只增加至多一。$M$ 却增加二，超额至少增加一，矛盾。

形式化要同时处理内边两个方向、共享的其他边和圈边。先在嵌套的两个区域上把割边同时写满，见 [`realizes`](Lean/FourteenTopCutTwo.lean#L82)。沿新面的公共边读到负一，其余两项各至多一，见 [`edge_neg`](Lean/FourteenTopCutAdd.lean#L92)、[`one`](Lean/FourteenTopCutAdd.lean#L102)。这三项的和恰是费用变化，见 [`price`](Lean/FourteenTopCutBest.lean#L81)、[`forbid`](Lean/FourteenTopCutBest.lean#L89)。

因此外侧所有紧邻面都为负。把面和及输入同时反号，再取补集，超额相同。对补集重复论证，原内侧的紧邻面只能是正。见 [`exchange`](Lean/FourteenTopCutMaximum.lean#L124)、[`sharp`](Lean/FourteenTopCutResult.lean#L68)。如果有任何区域违反不等式，一定有一批满足指定朝向的区域也违反，见 [`enough`](Lean/FourteenTopCutResult.lean#L96)。

## 二　为什么一份预填表就够

对任何合格区域，$U^0$ 在每条朝外的内割边恰写正一。选中面之间的边成对相消。于是

$$
\sum_{f\in A}d_f=M(A)-b(A)-c(A)=E(A).
$$

见 [`score`](Lean/FourteenGapScore.lean#L108)。对全表同样成立，此时没有割边。至此把不等式检验化成了面上的普通加法，见 [`exact`](Lean/FourteenGapResult.lean#L77)、[`ports`](Lean/FourteenGapResult.lean#L90)。这里说的是可以不考虑其他区域，并没有声称要考虑的区域数量一定很小。

## 三　从一份固定标记往返

有零边表就能恢复第一位。结合校准后的面号，可以得到三值边表。圈上恰好两项非零，绕圈总和模四为二，所以两项同号。已校准一条为正，另一条也为正，见 [`chosen`](Lean/FourteenFeasibilityAnchor.lean#L70)。

反过来，余数检查通过，由[逐边容斥](face-cuts.md)恢复一份三值边表。每面恰有一条零边。同号内边一定读零，因此原先要求的全部标记都被包含。见 [`marks`](Lean/FourteenFeasibilityRecover.lean#L96)、[`recover`](Lean/FourteenFeasibilityRecover.lean#L114)。

允许选标记和五圈位置得到 [`four_iff_gap`](Lean/FourteenFeasibilityResult.lean#L100)。如果邻接与奇偶先各自处理，剩下的困难就是怎样让所有合格区域的余数同时满足上界。下一步再利用[未标记的连通性](shared-pairs.md)缩小选择范围。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
