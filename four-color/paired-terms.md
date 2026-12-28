# 把已选的面和余下的面放在一起

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [按簇计重](whole-cluster.md) · [两侧互动](paired-rim.html) · [共同四位](rim-space.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

设 $T,U$ 是同一张归约盘上互补的两批面。内部每条边恰在两张面上，外环每条边只在一张面上。从 $T$ 换到 $U$，内部边的奇偶一律不变，外边界五条边的奇偶一律反转。所以模二矩阵满足

$$
A_T+A_U=A_{\partial}.
$$

## 一　共同部分连内部取值也相同

拿 $p\in K_T$，此时 $A_U p=A_\partial p$。外五环的邻接核恰好要求隔一位同值，沿奇环走完便是五处全同。于是

$$
K_T\cap K_U=\{p\in K_T:\ p\text{ 在五处全同}\}
=\{p\in K_U:\ p\text{ 在五处全同}\}.
$$

两边连每一个内部位置的取值都能原封不动地保留。故 $c_T=c_U$，记作 $c$。见 [`rows`](Lean/FourteenBoundaryMassCommon.lean#L78)、[`common`](Lean/FourteenBoundaryMassCommon.lean#L82)、[`preserved`](Lean/FourteenBoundaryMassCommon.lean#L99)。

总面数为奇数。把偶数张的一方记作 $T$，这对在四比一总权中的净贡献为

$$
b_T-b_U=(h_T-h_U)c.
$$

平方权中额外的 $12c$ 在每一对里都抵消，见 [`zero`](Lean/FourteenBoundaryMassCommon.lean#L110)。Lean 按表中位置取补，证明了两侧投影各自数遍原来的所有子表，见 [`first`](Lean/FourteenBoundaryMassPairs.lean#L97)、[`second`](Lean/FourteenBoundaryMassPairs.lean#L108)。不用假设每一对都非负，直接相加，等于原来的四比一总权，见 [`pair`](Lean/FourteenBoundaryMassResult.lean#L92)、[`exact`](Lean/FourteenBoundaryMassResult.lean#L110)。严格正性与一般四色等价，见 [`four_iff`](Lean/FourteenBoundaryMassResult.lean#L128)。

## 二　不同报告也得彼此相容

取任意 $p\in K_T,\ q\in K_U$，不要求它们有任何一处同值。对称性给出 $q^T A_\partial p=0$。因此它们在外边界的读数 $\rho,\tau$ 必须满足

$$
\Omega(\rho,\tau)=\sum_i
(\rho_i\tau_{i+1}+\rho_{i+1}\tau_i)\equiv 0\pmod2 .
$$

见 [`orthogonal`](Lean/FourteenComplementRimPair.lean#L101)。由于边界各簇可以独立赋值，**任取一侧的一簇，再选另一侧的一簇，从前者走外环一步到后者的有向走法总是偶数条**。两簇允许交叠。这里把两种方向分别数，见 [`on_classes`](Lean/FourteenComplementRimPair.lean#L116)。

特别地，若一侧可只点亮 $i$，另一侧便要把 $i-1,i+1$ 读成一样。于是那两处都不可能是单点簇，见 [`lock`](Lean/FourteenComplementRimLock.lean#L91)、[`neighbors`](Lean/FourteenComplementRimLock.lean#L103)。

## 三　五个位置最多怎样分

把两边的单点标志分别写成 $a_i,b_i$。上面给出 $a_i+b_{i+1}\le1$ 和 $b_i+a_{i+1}\le1$。求和得到 $h_T+h_U\le5$。若等号成立，两列中每一处不等式都得取等，故 $a_i=a_{i+2}$，五个 $a_i$ 必全同。所以只要两边各有一个单点，合计就至多四个。见 [`at_most`](Lean/FourteenComplementRimBudget.lean#L106)、[`equality`](Lean/FourteenComplementRimBudget.lean#L110)、[`both`](Lean/FourteenComplementRimBudget.lean#L128)。

单点数和独立位数要分开。下一节的[四位上界](rim-space.md)对没有单点的簇也有约束。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
