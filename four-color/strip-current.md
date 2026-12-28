# 把第三点归到两簇，消去所有折返

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [不可跳过的跨根边](root-strip.md) · [四个根的交叠](four-root-current.md) · [九点图](moving-path.html) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

[前篇](root-strip.md)沿着两根之间的三角面走，发现每条跨根边都必须用到。如果观察者关心的是**图上顶点之间的传递**，哪些地方把信号带走，哪些地方会把信号原路送回？

这一篇先把颜色也撤去。保留项目的平面五轮、删点图上一张最短的定向三角面表、图的实际边与面表所接触的边相符。这三项定义了 [sheet](Lean/FourteenStripFlowSheet.lean)。原同表场景自动满足，见 [`underlying`](Lean/FourteenStripFlowSheet.lean#L31)。此处没有要求五个起点都有标准实现，也没有预置三份实现。

## 一　最少的读数

在顶点上标出两簇 $L,M$，不要求它们覆盖整张图。只作两个约定。

1. 没有顶点同时属于两簇。
2. 若一条边两端分属两簇，它所在的每张三角面的第三点也属于这两簇之一。

这里连同簇内的连通性都没有用到。沿五圈 $P,Q,R,S,T$ 依次读到

$$
\text{两簇之外},\quad M,\quad L,\quad L,\quad M .
$$

把两端分属两簇的边称作跨边。对一条内部跨边，设 $(x,y,z),(y,x,w)$ 是它两侧真实面，按面表原方向取序。赋给 $x$ 到 $y$ 的量为

$$
j(x,y)=[z\in M]-[w\in M].
$$

若第三点属于同一簇，两次贡献相消。若分属两簇，保留值为 $+1$ 的那个方向。每条留下的边只有一个方向，见 [`only_way`](Lean/FourteenStripFlowArc.lean#L37)。沿任一面的循环重排都不改变面表方向。

## 二　自由选权，再让整张表同时回答

给每个顶点任意写一个整数 $f(x)$，同一个顶点每次出现都必须用同一个整数。定义 $f_M(x)=[x\in M]f(x)$。对一张面 $(x,y,z)$，有

$$
\sum_{\rm cyc}[xy\text{ 跨边}][z\in M]\,(f(x)-f(y))
=\sum_{\rm cyc}[xy\text{ 跨边}]\,(f_M(x)-f_M(y)).
$$

跨边出现时必有一个单独的顶点和另两个同簇的顶点。第三点在 $M$ 时，左边两项中的单独顶点相消。第三点都不在 $M$ 时，右边仅有的那个 $M$ 点也自己相消。见 [`local_sum`](Lean/FourteenStripFlowFlux.lean#L26)。

沿面表相加，右边的内部边双向抵消，外圈剩 $f(Q)-f(T)$。左边把同一条内部边的两次出现合并为 $j(x,y)(f(x)-f(y))$，另有两条外圈跨边 $QR,ST$ 的单侧项。见 [`green`](Lean/FourteenStripFlowFlux.lean#L54)、[`flux`](Lean/FourteenStripFlowFlux.lean#L61)。

把这两项移过去，只会改变端点。令 $a$ 为入口，$b$ 为出口。

| 看哪条圈边的内侧第三点 | 第三点属 $M$ | 第三点属 $L$ |
| --- | --- | --- |
| $QR$ 决定 $a$ | $R$ | $Q$ |
| $ST$ 决定 $b$ | $S$ | $T$ |

得到整数恒等式，内部跨边每条选一次方向即可

$$
\sum_{xy}j(x,y)\big(f(x)-f(y)\big)=f(a)-f(b).
$$

见 [`shift`](Lean/FourteenStripFlowResult.lean#L54) 和 [`endpoint_diff`](Lean/FourteenStripFlowResult.lean#L66)。换写边的方向会使两个因子同时反号。选 $f$ 为单点的指示函数，就得到每一点的流出量减流入量。

## 三　让一个问题本身成为权

从 $a$ 出发，只沿留下的箭头走。给所有可达点写零，其余点写一。如果 $b$ 到不了，右边为 $-1$。左边要有负贡献，就必须有一条箭头从可达点走到不可达点。这与可达的定义冲突。

因此**消去所有同簇折返以后，仍有从 $a$ 到 $b$ 的真实有向路**。见 [`along`](Lean/FourteenStripFlowPath.lean#L35) 与 [`through`](Lean/FourteenStripFlowResult.lean#L74)。这里没有说所有留下的边都在这条路上，还可以有闭路。

## 四　回到两根

取一份标准着色 $A,B,A,C,D$，只要求 $Q,T$ 在同一条 $BD$ 连通分量中。让 $L$ 是 $R$ 所在的 $AC$ 分量，$M$ 是 $Q$ 所在的 $BD$ 分量。第三点总能沿一条同组边加入其中一方。若 $P$ 也在 $L$，从 $P$ 到 $S$ 的 $AC$ 路与从 $Q$ 到 $T$ 的 $BD$ 路会给出交错的两条不交路径，被五轮平面性排除。见 [`regions`](Lean/FourteenRootCurrentRegions.lean#L61)、[`linked`](Lean/FourteenRootCurrentRegions.lean#L71)。

保留的每条有向边两侧都出现四个不同颜色。$x,y$ 与两侧第三点分别相邻，第三点之间又因分属异组不能同色。见 [`convert`](Lean/FourteenRootCurrentPath.lean#L47) 和 [`forced`](Lean/FourteenRootCurrentPath.lean#L62)。这使上一节只用两种归属得到的路径，在实际图上逐步都有两张面共同见证。

下一步[用另一对色簇当量尺](four-root-current.md)，测一测这条路到底跨过了哪些指定分量。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
