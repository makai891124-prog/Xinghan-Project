# 把两份报告的全部异同固定下来，能得到什么等式

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [一整簇换向](agree-switch.md) · [边界的乘积式](four-products.md) · [第二位的限制](weak-gap.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

给外圈读数 $\rho$，记 $N(\rho)$ 为所有内部实现的数目。这里仍然只用[一位合格条件](weak-sides.md)，即任意三个两两相邻的点不能全同。盘外没有参加计算的点统一读零，避免重复计数。

## 一　先不把差表求和

令 $r=p\oplus q$ 是两份报告在**全部顶点**的异同表。固定 $r$ 后，记 $M_r(\rho,\tau)$ 为第一份边界为 $\rho$，第二份为 $\tau$ 的有序对数。选定 $p$ 就能恢复 $q$，于是

$$
N(\rho)N(\tau)=\sum_r M_r(\rho,\tau).
$$

若 $r$ 在边界上与 $\rho\oplus\tau$ 不符，分组为空。见 [`product`](Lean/FourteenTwinFieldBasic.lean#L115)、[`mismatch`](Lean/FourteenTwinFieldBasic.lean#L129)。

在 $r$ 值固定的某个连通分量中同步翻两份，差表不变，第二次照做会复原。设这簇在外圈只碰到位置 $i$。记 $T_i$ 为把边界的第 $i$ 位翻转。则

$$
M_r(T_i\rho,T_i\tau)=M_r(\rho,\tau).
$$

关键是同一张全图差表决定在哪里翻，见 [`reaches`](Lean/FourteenTwinFieldPatch.lean#L108)、[`inverse`](Lean/FourteenTwinFieldPatch.lean#L150)、[`amount`](Lean/FourteenTwinFieldResult.lean#L127)。

## 二　从两条路得到四项

若边界异同为 $10010$，则在每张相符的全图差表中，至少能选到下面两簇中的一簇。

* 从 $0$ 出发沿一走，外圈只碰到 $0$。
* 从 $4$ 出发沿零走，外圈只碰到 $4$。

这是同一张平面图上交错端点的分离，见 [`alone`](Lean/FourteenCrossBalanceAlone.lean#L117)。把 $M_r(\rho,\tau)$ 简写为 $M$，两份都翻外圈位置 $i$ 后的计数写为 $M_i$，翻两处的写为 $M_{04}$。若可翻 $0$，就有 $M=M_0$ 且 $M_4=M_{04}$。若可翻 $4$ 则交换角色。故**每一张差表自己**都有

$$
M+M_{04}=M_0+M_4 .
$$

见 [`per_mask`](Lean/FourteenCrossBalanceResult.lean#L108)。现在才求和，得到 [`four_terms`](Lean/FourteenCrossBalanceResult.lean#L126) 的乘积恒等式。即使给每张差表独立加权，只要同一差表在四项中权相同，逐表等式仍在。加权后是否还会分解成单份计数的乘积，需要重新证明。

[代入两组读数](four-products.md)可以检查这条式子到底比“至少有一个出口”多保留了什么。这里的出口始终指一位报告通过全部三角形。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
