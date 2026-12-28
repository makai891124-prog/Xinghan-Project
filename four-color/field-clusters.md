# 两簇可以交叠，第三簇在哪里？

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [局部标架](frame-fields.md) · [读三份记录](triple-fields.md) · [操作七面](frame-fields.html) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

**三簇判据**　在一份内部平衡的面符号上，找到三簇面。每簇可单独翻号而保持内部平衡，并且单翻能改变边界。在每一对簇的交叠中，原来符号在每个顶点的和都被三整除。那么存在补回中心的合法四色。见 [`three`](Lean/FourteenClustersResult.lean#L33)。互不共面的版本见 [`disjoint_three`](Lean/FourteenClustersResult.lean#L46)。

这里没有要求三簇覆盖全图，也没有要求三簇能一起翻。下面说明为什么只问三次两两交叠就够。

## 一　什么叫一簇面能单独翻动

固定面表，转动一个定向三角形的三个起读位置，仍然算同一张面。取满足这个条件的一批面 $A$，可以不连通。令 $q_x(A)$ 只加这一批在点 $x$ 上的原符号。把 $A$ 中的符号取反，记新场为 $\sigma^A$。逐项相减就有

$$
q_x(\sigma^A)=q_x(\sigma)-2q_x(A)\equiv q_x(\sigma)+q_x(A)\pmod3.
$$

因此，单翻合法当且仅当 $q_x(A)$ 在全部内点归零。另要求至少有一处外点非零，才能看到边界改变。两条结论分别见 [`permitted`](Lean/FourteenClustersSwitch.lean#L58)、[`free.changes`](Lean/FourteenClustersMixed.lean#L82)。

翻动 $A$ 后再看 $B$，$B$ 的贡献变为原贡献加上 $q_x(A\cap B)$，见 [`mixed`](Lean/FourteenClustersMixed.lean#L57)。所以交叠可以非空，检验的是交叠项的符号净量。这里要求内外所有点都测不到交叠贡献。只在内部测不到时，另有[三份记录的做法](triple-fields.md)。

## 二　若补不回去，五圈可能说什么

记五处读数为 $Q$。以下都按模三计算，取负号表示剩余类 2。若无出口，任何内部平衡的场只能给出同一基本序列的循环移位或整体反号

$$
(0,1,-1,-1,1).
$$

证明先恢复删点着色。五个位置必有一次复用，取它为 $A,B,A,C,D$，四个字母的取值两两不同，否则已能补回中心。三角形 $ACD$ 的三条色差方向各异，$AB$ 与 $AC,AD$ 都不同，故与 $CD$ 同方向。把相邻边的方向相减，就得到上面的次序。见 [`reroute`](Lean/FourteenRimSignalPattern.lean#L52)、[`at_merge`](Lean/FourteenRimSignalRead.lean#L31)、[`single_zero`](Lean/FourteenRimSignalRead.lean#L49)。

## 三　两个自由选择给出一个方格

把两簇均不翻、只翻 $A$、只翻 $B$、两簇先后都翻的读数记成 $Q,R,S,T$。若交叠项在每点都为零，四份场都内部平衡，并且

$$
Q+T=R+S\pmod3,\qquad Q\ne R,\quad Q\ne S.
$$

方格由真实的逐面翻动得到，见 [`moves`](Lean/FourteenClustersPair.lean#L36)。下面只使用外圈的五个位置。

把每处读数加上左右邻居之和的两倍。对于零点为 $i$、整体符号为 $k\in\{1,-1\}$ 的基本序列，此线性变换在 $i$ 给 $k$，其余四处给 $-k$，见 [`wave.probe_value`](Lean/FourteenRimSignalProbe.lean#L40)。也可写成 $2k\,\mathbf1_i-k$。

四个零点至多占四席，余下一席同时看见四个背景值。所以 $k_Q+k_T\equiv k_R+k_S$。两边都在 $\{-2,0,2\}$ 里，模三相等就已在整数上相等。消掉背景后，四个带号单点也满足同一个模三方格等式。见 [`fifth`](Lean/FourteenRimSignalLift.lean#L35)、[`square.lift`](Lean/FourteenRimSignalLift.lean#L56)。

把右侧移到左侧。四个系数是两个正一、两个负一，因此任何位置的系数和都在 $[-2,2]$ 内。模三为零就只能精确相消。$Q$ 的系数需要反号回应。若由 $R$ 或 $S$ 回应，零点和相位都相同，整条边界也相同，与单翻可见矛盾。只能由 $T$ 回应。于是

$$
T=-Q,\qquad S=-R.
$$

见 [`antipodal`](Lean/FourteenRimSignalResult.lean#L65)。特别地，在原场上两簇各自的边界贡献之和恰好等于全部边界读数，见 [`complete`](Lean/FourteenClustersPair.lean#L53)。

## 四　第三簇迫使出现出口

假设有三簇，逐对重复上一段。三份单翻读数两两相反，便都等于零。可是五处全零会让五圈上每隔一席都同色，因圈长为奇数，终将迫使相邻同色。见 [`cannot_vanish`](Lean/FourteenClustersPair.lean#L63)。

这就给出开头的三簇判据。**没有出口时，一份场的任意互不共面的可翻分解，至多两簇能改变边界。** 一份场中可以存在许多能改变边界的翻动，代价是它们之间有可测的相互影响。这与上轮给同一个边界下的[内部分组数](four-seats.md)设下界是两种不同的计数。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
