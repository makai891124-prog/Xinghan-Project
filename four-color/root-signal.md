# 从两位相关，读出有多少份实现必须连回外圈

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [单翻判据](free-port.md) · [奇阶观测](odd-signs.md) · [四维方向](four-directions.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

在[外圈五位](five-phases.md)的同一标定下，固定有限支撑。取 $j\ne4$，在全部合法报告对上数

$$
C_{4j}=\#\{\rho_4=\rho_j\}-\#\{\rho_4\ne\rho_j\}.
$$

另记 $R_4$ 为这些报告对中，$Z_4$ 能沿 $q=1$ 的顶点接到 $Y_1$ 或 $Y_3$ 的实现数。一个实现即使有很多条路径也只记一次。则

$$
-R_4\le C_{4j}\le R_4 .
$$

这是 [`pair`](Lean/FourteenRootSignalResult.lean#L66)。**只看两个外沿方向，就能给实际连接出现的次数一个下界。** 不必先假设无出口，也无须假设两点相邻。

## 一　把不带根路的实现两两配完

给每份实现按 $\sigma_4\sigma_j$ 记 $+1$ 或 $-1$。固定第二份报告 $q$，若 $Z_4$ 所在的同号分量不碰外圈，就在这个分量上翻转 $p$。这个操作不动 $q$，做两次复原，恰好只改变第 4 席的方向。因此每一对的两项相消，见 [`cancel`](Lean/FourteenRootSignalCancel.lean#L66)。

留下来的每份实现都有根路，最多贡献一个单位。举个纯计数的例子，若同向 17 份，反向 9 份，则至少 8 份带有根路。还可能有更多带根路的实现正负相消。不能由零差额断言没有路径。

## 二　沿着这个方向可以更细地问

允许先按另外四位任意分组，再给每组一个整数权重。第 4 席依旧以符号 $\sigma_4$ 进入读数。每一个分组都可以使用同一个对合，因此

$$
\sum_{p,q} \sigma_4\,F(\rho_0,\rho_1,\rho_2,\rho_3)
=
\sum_{p,q\ \text{有根路}} \sigma_4\,F(\rho_0,\rho_1,\rho_2,\rho_3).
$$

见 [`observe`](Lean/FourteenRootSignalResult.lean#L56)。一般地，只要一次单翻导致权重反号，就有相同的定位结论。绝对值不超过 1 的权重都有数量界，见 [`localize`](Lean/FourteenRootSignalLocal.lean#L62)、[`bounds`](Lean/FourteenRootSignalLocal.lean#L83)。若总和非零，还能找到一份权重非零且有实际根路的实现，见 [`detected`](Lean/FourteenRootSignalResult.lean#L77)。

把这件事与[整体反向](odd-signs.md)并读。整体反向会消去奇阶量。单翻只在没有接回外圈的那批实现上可用。对留下来的偶阶相关，第二种消去能追问它具体落在图上的哪里。不同读数给出的根路仍可能由不同实现承担，不能把几个下界直接相加当作同时存在的证据。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
