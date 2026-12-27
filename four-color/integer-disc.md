# 为什么同一面表足以控制任意整数闭走

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [表内外着色](table-core.md) · [只看可见分组](visible-masks.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

在交点反复出现、路径合流的讨论里，常用到一句话，绕一圈的总量可以拆成很多三角形的总量。此前有些定理把这一步单列为几何条件。这里把它从平面五圈和一张有向面表推出，适用范围先说清楚。

* 在任意一张最短表的可见部分，成立 [`disc_span`](Lean/ThirteenDiscIntegral.lean#L40)。
* 若原图是本项目 [Critical](Lean/Reduction.lean#L159) 意义下的最小反例，**整张删心图**也成立，见 [`critical_span`](Lean/ThirteenDiscIntegral.lean#L50)。给定一张有向面表即可，一次性取得三角形生成、最短表、邻点沿面相连和全部实边覆盖，见 [`critical_geometry`](Lean/ThirteenDiscIntegral.lean#L56)。

这里的平面性、轮心及五圈是 [Wheel](Lean/Fixed.lean#L21) 的条件。有向面表要求面由实边构成，所有有向边成对抵消后恰好留下指定方向的五圈。本文没有从任意平面图构造这样的表。

## 一　把边数、面数和顶点数放回同一张图

在同一删心图中取一张面数最少的表 $F$。令 $S$ 为出现过的顶点，$H$ 为删心图在 $S$ 上保留的所有实边。记 $n=|S|$，$e$ 为这些无向实边的条数，$f$ 为面数。形式化中 $2e$ 直接用度数和表示。

[表内路径定理](hidden-paths.md)说明每条可见实边都在表中出现。没有以某一方向出现的边，只能在反向出现，并且净方向留在外圈。因此把所有有向实边放进三角面的边表再补上反向五圈，就有

$$
2e\le 3f+5.
$$

这一步只用覆盖，见 [`side_budget`](Lean/ThirteenDiscSides.lean#L44)。把轮心接回去，至少多出五条边。用项目已有的平面边数上界，得到 $e+5\le3(n+1)-6$，即 [`disc_bound`](Lean/ThirteenDiscCone.lean#L49) 中的 $e\le3n-8$。两式合起来给出

$$
e+1\le n+f.
$$

## 二　逐次删除一条边和一个面

[`prepared`](Lean/ThirteenDiscStart.lean#L60) 把连通性、面由实边构成、有向边位置不重复和任何非空子表都不能净量为零放到同一处。最后一条来自最短性。若某个非空子表各边净量全为零，把它整个拿掉会留下更短的同界面表。

只要还有面，[`open_flow`](Lean/ThirteenEliminateOpen.lean#L42) 就给出一条正净量边 $x\to y$。有向位置不重复，故反向位置缺席，这条无向边也只属于剩余表的一个面。设第三点为 $z$。从工作图删边 $xy$，从工作表删去该面。经过 $xy$ 的路可改走 $x,z,y$，连通性不变。顶点仍用原来的 $S$，边数和面数同时减一。后续每一步仍有上述性质。

面用尽后，余图连通，至多 $n-1$ 条边。连通性又要求至少 $n-1$ 条，故恰是一棵树。于是开始时 $e+1=n+f$。代回两个界，得到

$$
e=3n-8,\qquad f=2n-7 .
$$

见 [`ready.strip`](Lean/ThirteenEliminateStrip.lean#L43) 及 [`disc_integral`](Lean/ThirteenDiscIntegral.lean#L29)。这里没有假定一幅画里哪些三角形看起来像面，也没有要求路径之间独立。

## 三　为什么是整数，而非只保留奇偶

给每条有向边记正反出现次数的差。闭走在每个顶点集合的切口上净流出为零。[`circulationOn`](Lean/ThirteenEliminateTree.lean#L29) 允许更一般的有限边列，只要求所有切口守恒，且净量非零处有实边。

删 $xy$ 之前，读出这条边的净量 $k$。减去 $k$ 份定向三角形 $(x,y,z)$，负数就反转三角形再取正份数。原来在 $xy$ 上的净量完全消掉，各切口依旧守恒。其余边即使已经被别的闭走使用，也只在同一个整数读数上相加。这是 [`integer_faces`](Lean/ThirteenEliminateInteger.lean#L48)、[`circulationOn.reduce`](Lean/ThirteenEliminateReduce.lean#L37) 和 [`generated.add_edge`](Lean/ThirteenEliminateReduce.lean#L62) 做的事。

最后的树上没有非零环流。删任意树边得到的切口只有这一条边穿过，故它的净量必为零。见 [`circulationOn.tree_zero`](Lean/ThirteenEliminateTree.lean#L40)。沿删除顺序倒推，得到每条有向边都相符的整数三角形分解。正反配对和排列的形式见 [`opposite_zeros`](Lean/ThirteenEliminateEqual.lean#L29) 与 [`generated.span`](Lean/ThirteenEliminateSpan.lean#L49)。

这一步保留的是每条边上的**代数出现次数**。在某处往返十次，与一次也不走有相同净量。若问题要求逐项跟踪未抵消的位置，仍要回到原始面表。后续的[可见分组](visible-masks.md)还会用同一顶点的五步和十步时间记录，来认出缩表前后究竟是哪一块在控制去向。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
