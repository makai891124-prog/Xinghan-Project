# 六帧，四个窗口，两张必须分开的面

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [升维的出发点](higher-view.md) · [前四步](open-orbit.md) · [二十步实例](volume-example.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

## 一　把时间留在同一行里

在[前四步的约定](square-loop.md)下，读出六份报告

$$
w_0,w_1,w_2,w_3,w_4,w_5 .
$$

每两份相继的报告合起来都能区分图上所有相邻点。外圈依次读成 $D_0,D_2,D_4,D_1,D_3,D_0$，其中 $D_i$ 只在 $i-1,i+1$ 取一。允许 $w_0,w_5$ 的内部实现不同。

对每个顶点 $x$ 保留六个时刻的值，造出四个坐标

$$
H_j(x)=w_{j-1}(x)\oplus w_j(x)\oplus w_{j+1}(x),\qquad j=1,2,3,4.
$$

相邻窗口有两份原始报告重叠，取的就是同两个函数。外面四列依次为 $A_4,A_1,A_3,A_0$。这里 $A_i$ 在 $i,i+1$ 取一。

对每个 $H_j$ 分别按[同号通向外圈的规则](rooted-area.md)积分成整数坐标 $J_j$。每条边的差保留或置零，每一个外点的读数都保留。见 [`exists_actual`](Lean/FourteenClockSheetWindow.lean#L50)。

## 二　四个窗口要一起算

依次看 $12,13,14,23,24,34$ 六个投影。整盘的二倍有向面积分别是

$$
(1,-2,2,1,-2,1).
$$

因此[全部面偶的行列式之和](four-directions.md)等于

$$
1\cdot1-(-2)(-2)+2\cdot1=-1 .
$$

见 [`outer`](Lean/FourteenClockVolumeResult.lean#L47)、[`exact`](Lean/FourteenClockVolumeResult.lean#L76)。这个负号来自列的顺序。三角面仍在原图上，任一面都用这四个坐标。

## 三　怎样把四维量读回时间

在一张面上记下每份报告唯一的同号边。若窗口 $j$ 的第一份与最后一份选了不同的边，中间那份又和两端都能拼，那么三份必选了三条不同的边。于是异或在这个面上恒定。积分后的坐标也不会变化。

因此，若第 $j$ 坐标在此面仍有变化，必有下面两件事同时发生。

1. $w_{j-1},w_{j+1}$ 在此面上选了同一条同号边。称为一次回返。
2. 三个顶点都能沿各自 $H_j$ 同值的路径走到外圈。

见 [`held`](Lean/FourteenClockSheetWindow.lean#L54)、[`back`](Lean/FourteenClockSheetWindow.lean#L82)。若第 $i,j$ 个坐标形成非零面积，除了两次回返，中间两份 $w_i,w_j$ 还要在这张面上选不同的边。理由是首尾选边相同，异或在本面上等于中间一份或其反向。若两份中间读数选了同一条同号边，那条边两端在投影上就重合了。见 [`joined`](Lean/FourteenClockSheetHit.lean#L90)。

## 四　强制出现的组合

取一对给出奇数行列式的面。甲面和乙面不共边，四个方向模二独立。行列式展开有六项，每一项把四个窗口配成两对，一对给甲，另一对给乙。总值为奇数，至少一项非零。

**结论**　在同一对面上，可以把四个窗口分成两对，各对都在所分配的面上同时回返、各自通到外圈，两份中间读数在该面又能拼成合法的两位。见 [`split`](Lean/FourteenFourWindowsPair.lean#L81)、[`clocks`](Lean/FourteenFourWindowsResult.lean#L53)。这没有规定哪一种配法一定出现。每次回返只问同号边是否复原。

[`joint`](Lean/FourteenFourWindowsJoint.lean#L60) 还允许四个窗口来自不同的三份报告，只要各自相继两份相容、都在同一个盘上，且外圈的四维量为奇数。对实际归约场景，假设无双重复用时会出现满足上述要求的六帧，并且首尾报告在内部不同，见 [`necessary`](Lean/FourteenFourWindowsResult.lean#L77)。

这里完成的是一次**必要条件**的推导。[十六点的例子](volume-example.md)能满足这些条件，同时另有补色办法。要推出一般四色结论，仍需利用所有长轨道在这张图上怎样相交、怎样共同使用内部自由度。

[五位的联合换向](five-phases.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
