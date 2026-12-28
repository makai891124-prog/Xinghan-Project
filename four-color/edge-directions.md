# 方向是怎样从一张面传到另一张面的

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [互补两簇](blank-faces.md) · [整数积分](local-integrals.md) · [交会的符号](signed-area.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

## 一　空面也在传递信息

给每条真实边一个三格读数 $U$，从哪一端看数值都一样。固定一簇面。在这一簇上，每张面三边读数各异。在其余空面上，三边读数全同。

为什么要让空面三边全同？在一个角读到的量是两边读数之差，空面要求每个角的差都为零。这反过来对三条边施加了相等的约束。沿着一串共边的空面，一直传递的是同一个值。

这样的边表与[允许空面的场](blank-faces.md)可以双向转换。先各自积分，再跨边同步零点，见 [`develop`](Lean/FourteenAxisDevelop.lean#L68)、[`as_layout`](Lean/FourteenAxisLayout.lean#L46) 和 [`restore_piece`](Lean/FourteenAxisLayout.lean#L86)。每张面三边的和在模三下为零，本身只说明它属于“全同”和“各异”这两种之一。指定哪一簇有读数，才区分这两种。

## 二　只留下两个方向，能从哪走到哪

选两个不同读数 $\alpha,\beta$，只保留读到二者之一的边。行走时可以换到同一条边的另一端，也可在同一三角面的一个角从一条保留边转到另一条。一般的共点不够，中间必须真有这个面。称这样的行走为穿面路径。

只在从一条起始边能走到的范围内交换 $\alpha,\beta$。这不会破坏任何一张面的“全同”和“各异”，见 [`shifted`](Lean/FourteenAxisResult.lean#L41)。若两条保留的外圈边互相走不到，交换会改变这两条边是否同值。另一方面，在没有出口且互补簇在边界可见时，任何同支撑重填都保持五圈读数至多相差整体反号。五圈读数是相邻方向的差，所以圈边之间是否同值丝毫不变。见 [`same_outer`](Lean/FourteenAxisOuter.lean#L55) 与 [`boundary_fixed`](Lean/FourteenAxisResult.lean#L66)。

**结论**　这两个方向覆盖的全部外圈边必定能互相走到。两个方向可以任取。见 [`all_linked`](Lean/FourteenAxisResult.lean#L73)。没有要求内部分离的闭路也与外圈连接。

## 三　从穿面路径还原分离的两侧

取任意允许通行的无向边集 $F$。如果能从圈边 $e_i$ 穿面走到 $e_j$，就存在原顶点上的整数 $p$，满足

$$
p(y)=p(x)\quad(xy\notin F),\qquad
p(Y_{k+1})-p(Y_k)=[k=i]-[k=j].
$$

第一个式子只对图上实际相邻的点说。证明见 [`integrate`](Lean/FourteenCutPathIntegral.lean#L65)。在每次转过一个角时，按**面表原有方向**，给进边记 $+1$，出边记 $-1$。每个面的和为零。一路相加，内部过渡抵消，只在起终边留下不平衡。给外圈缺失的反向边补数，就能使用[整数积分](local-integrals.md)还原 $p$。即使途中折返或共用一段，逐项相加仍然有效。

现在第一路从 $e_2$ 到 $e_4$，第二路从 $e_0$ 到 $e_3$。把前一路的允许范围收缩到从起点可达的部分，取上面的 $p$。圈上五点的值相对首点依次是 $0,0,0,1,1$。如果后一路一直避开前一路可达的边，沿途的 $p$ 就必须相同，却从零走到了一。这给出 [`interlace`](Lean/FourteenCutPathResult.lean#L55)。用各条实际路径走过的无向边作允许集，也可读出两条路径不能完全错开。

## 四　一条外面从没出现过的边

取前篇第二簇 $B$，让 $e_4$ 的方向读数为零。由五席的 $+1,0,-1,+1,-1$ 逐步恢复圈边

| 圈边 | $e_0$ | $e_1$ | $e_2$ | $e_3$ | $e_4$ |
| --- | --- | --- | --- | --- | --- |
| $U$ | 2 | 2 | 0 | 2 | 0 |

见 [`normalize`](Lean/FourteenHiddenAxisBase.lean#L66)。若没有出口，方向 $\{0,1\}$ 连通 $e_2,e_4$，方向 $\{2,1\}$ 连通 $e_0,e_3$。两路必共用一条可达边，它的方向只能是 $1$，五条外圈边无一如此。见 [`unavoidable`](Lean/FourteenHiddenAxisMeet.lean#L76)。

仅有一次交会，可能分辨不出路径穿过还是退回。下一篇[给交会附上符号](signed-area.md)，让不同位置的贡献可以相加。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
