# 当五条外沿边各多出一个观测点

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [升维的出发点](higher-view.md) · [连续六帧](time-volume.md) · [单独翻动一位](free-port.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

最初我们问，观测者沿一条线只得到一串闪烁的点，凭什么把记录还原成一个整体？这次把问题放在一张具体的图上。沿五圈走，每到一条边，只看它旁边那张三角形的第三点。**把五个观察者的记录放进同一个五维立方体，可以看出各自单看时看不出的约束。**

本文说的“无出口”是删去中心 $v$ 后，整张图没有任何一种合法四色着色让五个邻点只用三色。以下均以此为假设，保留[五轮与平面性](Lean/Fixed.lean#L21)。不把一条轨道尚未走出当成整张图无出口。

**联合反向定理**　固定五圈上的颜色。对任意一份符合这组边界的实现，都能换到另一份实现，使五个第三点同时取各自余下的另一个颜色。每一组五位读数与其全反的实现数完全相同。前半句见 [`all_five`](Lean/FourteenPhaseStepsSigns.lean#L54)，后半句见[联合计数](phase-mass.md)。这不要求整幅图十步复原。

## 一　每一位记录什么

记外圈为 $Y_0,\ldots,Y_4$，下标模五。任选 $Z_i$ 使 $Y_i,Y_{i+1},Z_i$ 构成一个真三角形。定义里没要求五个 $Z_i$ 互异，也没要求每条边只配一张面。每次起读沿用同一组选点。

沿用[两份相容报告](open-orbit.md) $p,q$。五圈的读数依次为 $01001,01010$，即各位置的颜色为 $00,11,00,01,10$。对 $Z_i$，排除它所邻接的两色，余下两者用一个方向位 $\rho_i$ 编码。

| $i$ | 读取 $\rho_i$ 的方式 | $\rho_i=0$ 时的颜色 | $\rho_i=1$ 时的颜色 |
|---|---|---|---|
| 0 | $p(Z_0)$ | 01 | 10 |
| 1 | $1-p(Z_1)$ | 10 | 01 |
| 2 | $1-q(Z_2)$ | 11 | 10 |
| 3 | $p(Z_3)$ | 00 | 11 |
| 4 | $1-p(Z_4)$ | 11 | 01 |

这是位置相关的标定。颜色可由位置、方向和同一对坐标唯一复原，见 [`boundary`](Lean/FourteenRimPhaseState.lean#L58)、[`read`](Lean/FourteenPhaseStepsSigns.lean#L46)。换用其他四色名称时先统一重命名，不能只改某一行。

## 二　同一份报告交接给下一位观察者

把起点向前移两席。旧的 $q$ 变成新的第一份报告，第二份报告换成 $r$。只要求相邻报告相容、边界读数正确，已有四位满足

$$
\rho'_i=1-\rho_{i+2}\qquad (i\ne 2).
$$

剩下的 $i=2$ 对应原来的 $Z_4$，恰好需要 $r(Z_4)=1-p(Z_4)$。见 [`four`](Lean/FourteenRimPhaseClock.lean#L46)、[`precise`](Lean/FourteenRimPhaseClock.lean#L56)。

具体怎样选择 $r$？取 $q=0$ 中从 $Y_2$ 出发的连通分量。在这个分量内保留 $p$，其余地方反过来。无出口时，平面分离与可换色性已经保证这个分量在边界只碰 $Y_2$，所以得到正确的新边界。所有 $q=1$ 的地方都取反，当然包括 $Z_4$。见 [`can`](Lean/FourteenRimPhaseAdvance.lean#L41)、[`step`](Lean/FourteenRimPhaseClock.lean#L65)。其他换法是否也一定如此，取决于[一条实际的路径](free-port.md)。

## 三　五次移动后，谁回到了原处

五次各走两席，位置回到原处，每一位反向五次。故

$$
(\rho_0,\rho_1,\rho_2,\rho_3,\rho_4)\longmapsto
(1-\rho_0,1-\rho_1,1-\rho_2,1-\rho_3,1-\rho_4).
$$

证明见 [`five_roll`](Lean/FourteenPhaseStepsReverse.lean#L46)、[`five_tick`](Lean/FourteenPhaseStepsReverse.lean#L51)、[`reverse`](Lean/FourteenPhaseStepsReverse.lean#L63)。每个物理点始终是同一个点。下一轮再走五次，五位回到起值。更深处的点仍有可能不同，[二十步实例](volume-example.md)展示了这个差别。

顺着这个区别还可以读出[哪几条空间边不能同时存在](relative-phase.md)，以及[奇数个方向相乘后为何消失](odd-signs.md)。这些都是必要条件。一般四色证明仍未完成。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
