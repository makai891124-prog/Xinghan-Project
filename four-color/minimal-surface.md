# 三处接触，中间那一处能否带走非零净量？

[下一节](unit-faces.md)由最短性推出每个实际面恰有一个正向单位，并给出[跨组同步的充分条件](gate-sync.md)。

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [推演总览](two-halvings.md) · [多入口守恒](many-entrances.md) · [单边排除](single-edge.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean) · [声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv)

**选定同一张最短有向面表后，中间那处的整数净量必须为零。** 这一步去掉了[上一节](many-entrances.md)对分量删点后仍连通的要求。允许多个入口，允许分量有任意多个割点。去掉这一要求的同时，结论只对**非零回应**断言唯一。普通接触仍可以很多。

设 $J$ 是外侧自由 BC 分量，$P$ 为满足四组双色路逐行取等的大块。沿用项目的五圈与禁子式平面性。取 $u\in J$，$a,b\notin J$。记

$$
\Phi_u(a,b)=\#(u,a,b)-\#(u,b,a),
$$

循环转动不改变计数。设 $\Phi_u(a,b)=n\ne0$。固定一行 $\sigma$ 和一种分组，在删轮心图上补上 $ps$，去掉 $J$，得到包含 $a,b$ 的两个外部双色连通块 $X,Y$，见 [`bank`](Lean/ThirteenBoundaryBanks.lean#L77)。

**恰有一组** $z\in J\setminus\{u\},\ d\in X,\ e\in Y$ 满足 $\Phi_z(d,e)\ne0$。而且

$$
\boxed{\Phi_z(d,e)=-\Phi_u(a,b)}.
$$

从 $z,d,e$ 出发，再用同一行同一分组配一次，恰好回到 $u,a,b$。这给出非零有向位置上的无不动点对合。见 [`paired`](Lean/ThirteenSurgeryPair.lean#L70)、[`paired_back`](Lean/ThirteenSurgeryResult.lean#L51)。这里交换的是配对方向，和时间演化十步后返回同一行是两个独立命题。

## 一　如何换一张面表，又不改变图上的历史

一个容易漏掉的问题是，项目中的有向面表允许重复三角面。从一条路所在的“内侧”选面时，单凭画法，未必能保证它代表表中的某一次出现。我们先在原图上选一张**三角面出现总次数最少**的表。所有边仍必须是实边，外边界仍是同一个有向五圈。只在证明中对自然数长度作下降，见 [`minimum`](Lean/ThirteenSurgeryProject.lean#L62)、[`minimize`](Lean/ThirteenSurgeryProject.lean#L65)。

取保持五席不动的点映射 $\pi$，每条边映到真实边或同一点。把每个三角面逐点映射，扔掉两个角重合的面。为什么剩下的仍是一张面表？

- 对任意反对称边权 $W$，退化面三边的和为零。其余面可以在像上算，也可以在原表用 $W(\pi i,\pi j)$ 算。原表的内边正反抵消，五席不动，故总和不变。见 [`images_sum`](Lean/ThirteenSurgeryImage.lean#L76)、[`project`](Lean/ThirteenSurgeryProject.lean#L30)。
- 逐条选取单位有向边权，就知道像表在每对顶点上的净次数。按次序从中取出五条边界边。余表的每个有向出现都有一个反向出现，归纳删除一对就能恢复原定义要求的排列证书。见 [`matched`](Lean/ThirteenSurgeryMatch.lean#L33)、[`peel`](Lean/ThirteenSurgeryPeel.lean#L35)、[`by_flow`](Lean/ThirteenSurgeryFlow.lean#L48)。

设 $T$ 是一个三角形，在删去 $T$ 后，有一块与其余五席都隔开。把这一块全部映到 $T$ 的某个角，其他点不动。穿出这块的边只能到 $T$，因而满足上述条件。若这块有顶点在表中出现，选它的一张面。第二个角也在这块里，任意映法都会退化。第二个角在外面，就映到这个角。两种情况都能严格缩短面表。故最短表中看得见的点都留在五席一侧，见 [`minimum.essential`](Lean/ThirteenSurgerySeam.lean#L47)、[`minimum.kept`](Lean/ThirteenSurgeryKept.lean#L28)。

这步只用映射构造**另一份候选表**来比较长度。挑好最短表以后，没有改动原图、初色或任何一个时刻的读数。若另一个论证给某张表规定了恰好十二个出现，也不能把这个数直接搬到最短表上。

## 二　由一个非零位置得到一条必须存在的绕行路

设 $u,a,b$ 是上面的三个点。净量非零，三条边均在原图中。它们组成的三角形 $T$ 避开 $q,r,s$ 三席。理由是控制点不在五圈上，邻点中的外点属 AD，排除了 $q,s$，外侧条件又排除了 $r$。见 [`avoid_middle`](Lean/ThirteenSurgeryRim.lean#L49)。

因此删去三个角后，$q,r,s$ 仍相连。$p,t$ 若还在，分别接到 $q,s$。由第一节，任何两个在最短表中出现、又不在 $T$ 上的点必有一条避开 $T$ 的路相连。特别地，另外两个实际承载净量的控制点 $z,w$ 必有这样的路。此路可以离开 $J$，完全使用删轮心图的真实边，见 [`minimum.same_piece`](Lean/ThirteenSurgeryKept.lean#L54)、[`around_triangle`](Lean/ThirteenSurgeryOutside.lean#L49)。

## 三　若 $u$ 截断 $z,w$，同一条路又不可能存在

假设三个点都接触同一对外部块 $X,Y$，且 $J$ 内从 $z$ 到 $w$ 的所有路都经过 $u$。从 $z,w$ 这两个端点看，分别有三条接线。

| 通往的角 | 除出发点以外，沿哪一块走 |
| --- | --- |
| $a$ | $X$ |
| $b$ | $Y$ |
| $u$ | $J\setminus\{z,w\}$ |

最后一行要小心。由分量连通，从 $z$ 走向 $u$，截在第一次到达 $u$ 的位置。途中不能先到 $w$，否则已经绕开 $u$。反向同理。再去掉重复经过起点的部分，见 [`until_middle`](Lean/ThirteenSurgeryMiddle.lean#L28)、[`middle_legs`](Lean/ThirteenSurgeryMiddle.lean#L35)。三块两两不交。

**同一列的两条接线可以在到达指定角之前合并吗？** 以 $a$ 为例。若能合并，就有一条在 $X\cup\{z,w\}$ 内绕开 $a$ 连接 $z,w$ 的路。从 $z,w$ 各自走向 $a$ 的路也可以避开另一端。现在看另外两列。从 $b,u$ 出发的两块都接到 $z,w,a$，其中接到 $a$ 用三角形的两条边。把这两块的接线分别收缩，保留边 $bu$。于是 $z,w,a$ 是同一条边的三个公共邻点，并且每一对都能绕开第三点和该边的两端。这违反[三路分离](cross-forest.md)，见 [`legs.cut`](Lean/ThirteenSurgeryLegs.lean#L43)。三个角依次应用这个论证。

因此从 $z$ 走向三个角、在真正触角前可以到达的部分，与 $w$ 一侧的对应部分完全不交。不同列由三块互斥保证，同列由刚才的分离保证。见 [`legs.no_mix`](Lean/ThirteenSurgeryBranch.lean#L38)、[`fan.disjoint`](Lean/ThirteenSurgeryFan.lean#L28)。

把这两侧的接线分别收成 $z,w$，保留三角形。两点都接到三个角。第二节的绕行路可能反复穿进、穿出两片收缩区。从起点一侧收缩，取最后一次离开时的边继续，再反向处理终点一侧。这条路仍避开三个角。现在看边 $ab$ 的三个公共邻点 $z,w,u$。两条到 $u$ 的路已经成了边，第三条就是保住的绕行路。又违反三路分离。收缩见 [`tripod.wall`](Lean/ThirteenSurgeryFold.lean#L28)，回到固定图的矛盾见 [`no_middle`](Lean/ThirteenSurgeryWall.lean#L65)。

## 四　从几何分离回到整数

若同一对块收到三个不同中心的非零贡献，前篇 [`distinct_counters`](Lean/ThirteenBoundaryResult.lean#L55) 保证其中一个中心截断另两个。哪一个居中由图决定。用 [`counter.move`](Lean/ThirteenSurgeryUnique.lean#L51) 将同一对外部块改从该中心的实际邻点标记，第二、三节就产生矛盾。故有 [`active_unique`](Lean/ThirteenSurgeryUnique.lean#L57)。到这里用的是平面性、面表最短性、点的外侧条件和分量内的连通。再用四组双色层取等，外部每一块在同一中心至多有一个邻点，所以三个顶点都确定，见 [`active_triple`](Lean/ThirteenSurgeryUnique.lean#L76)。

由前篇 [`get_counter`](Lean/ThirteenBoundaryExact.lean#L51)，至少有一个反号的实际回应。选定它后再把两个中心拿掉。若余量非零，就能从有限支撑表中逐点取出一个非零贡献者，产生第三个中心。于是余量为零，合计反号提升为逐值反号。见 [`live_sum`](Lean/ThirteenSurgeryResidue.lean#L59)、[`zero_rest`](Lean/ThirteenSurgeryResidue.lean#L73)、[`active_value`](Lean/ThirteenSurgeryPair.lean#L51)。整个论证保留有向出现的整数次数。

## 五　量词与尚未闭合的一步

在三块、无双重复用、有向面表和三角形生成闭走的条件下，[`three_paired`](Lean/ThirteenSurgeryResult.lean#L75) 先选一张最短表，再在这张表上重用[三块回返](single-edge.md)的全部论证。对同一大块，[`pairedBC`](Lean/ThirteenSurgeryResult.lean#L62) 同时覆盖所有满足外侧条件的控制位、所有实现和两套分组。结论可以写为

$$
\exists\,\mathcal F\quad \forall J,\sigma,k\quad
\forall \text{非零位置}\ i\quad \exists!\ i'\quad
i'\text{ 为同一对块内的非零回应}.
$$

若想照搬[只翻一条边时的证明](single-edge.md)，还要知道第一帧和第七帧读出的外部块怎样在**同一对物理位置**上配合。上式允许 $i'$ 依赖 $\sigma,k$。各自有唯一回应，尚不能推出两个回应相同。也尚未排除所有三块情形和更多分组。这条路线尚未给出一般四色证明。

本篇只用面表递降、收缩路径、整数求和与局部逻辑推理，不调用平面构形分类表。在 `four-color/Lean` 下运行 `python -B verify.py --replay` 可复核。
