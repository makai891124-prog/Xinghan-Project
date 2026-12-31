# 一条边错了，另一张卡片还有多少种填法

[三次二分](THREE-CUTS.md) · [全图的整数立方和](CUT-CUBE.md) · [程序](cut_demo.py) · [目录](README.md)

先固定整张图上的第一份记录 $x$。只留下两端 $x$ 相等的边，得到子图 $B_x$，孤立点也保留。假如第二份记录 $y$ 把 $B_x$ 的每条边都分开，合起来就能给全图着色。下面暂时接受一个错误，要求第一份和第二份恰好共同漏掉一条指定边 $e=ab$。

|记号|问题|Lean 名称|
|---|---|---|
|$M_x(e)$|哪些 $y$ 让共同漏掉的边恰为 $e$|`missedOnly`|
|$P_x(e)$|其中又有哪些 $y$ 自己得了 $2(n-2)$ 分|`topPair`|
|$K_x$|哪些开关能让每条 $B_x$ 边的两端一起翻或一起不翻|`fixedRows`|
|$I_x(z)$|翻转开关 $z$ 时，$B_x$ 中哪些边恰有一端被翻|`interiorCut`|

如果 $M_x(e)$ 非空，就说可以把 $e$ 留作唯一错误。此时 $|M_x(e)|=|K_x|$。更换这条边时，分母不变。

## 一　为什么要看同一个子图

给定一种只错 $e$ 的填法 $y$。做一次逐点加法 $y\mapsto y+z$。共同漏掉的边集恰好从 $\{e\}$ 变成它与 $I_x(z)$ 的对称差。于是

- 维持这一个错误，当且仅当 $I_x(z)$ 为空。此时 $z$ 在每个连通分量上都是常数，随意选择各分量翻或不翻。用 $y$ 加一次把 $K_x$ 送到 $M_x(e)$，再加一次就能回来。
- 消去错误，当且仅当 $I_x(z)=\{e\}$。
- 把错误搬到另一条边 $j$，当且仅当 $I_x(z)=\{e,j\}$。

如果可以把唯一错误搬到第一位不同的一侧，只要把这次翻转限制在原来那一侧，就消去了错误。因此无法补完的 $x$ 能留下的所有单个错误，都在同一侧。这几条都不需要平面性。连通分量有 $c$ 个时，第一条的开关数就可以手算为 $2^c$。

## 二　局部几何能看出谁达标

现在要求 $x$ 达标。图是简单平面图，$n\ge4$，边数 $3n-6$，$a,b$ 恰好有两个公共邻点 $c,d$。Lean 的 [CutSite](RimProbeCutCollapse.lean) 还要求删除 $a,b$ 以及任取一点不会把剩余图分离，详见 [AroundEdge](TwoContacts.lean)。这一组都是图本身的条件。

把 $a,b$ 合并。对一张两端相同的记录 $w$，只有通向公共邻点的两条得分边合并时才会少一分。新图的二分上界比原来少两分，所以

$$2\le D(w)+\#\{i\in\{c,d\}:w_i\ne w_a\}.$$

这保证 $x_c,x_d$ 都与 $x_a$ 不同。对 $y\in M_x(e)$，记录两个相对读数

$$(y_a+y_c,\ y_a+y_d).$$

**$y$ 达标当且仅当两个读数都是 1。** 必要性由合并给出。反过来，此时 $x+y$ 在 $a,b,c,d$ 上全部相同，合并式迫使 $D(x+y)\ge2$。只错一条边时三份损失合计为 2，所以 $D(y)=0$。

## 三　为什么正好四分之一

这一节增加一个**反证假设**。取一张点数最少、同样点数中边数最大的不可四色着色平面图，项目中记作 `MaximalNet`。假设它存在，任意一条边都能合并到更小的图并完成着色。拉回原图便只错这一条边。三份损失之和为 2，至少有一份损失为零，换坐标将它放在第一位。

在任意给定的达标 $x$ 和可留下的单个错误 $e$ 上，利用 [平面分离](EdgeBarrier.lean) 和 [颜色交换](ChangeSide.lean)，可以固定 $x$ 和 $y_a$，独立指定 $y_c,y_d$。若两个交换相互阻挡，那条连接就给出消去错误的办法，与反证假设冲突。所以四个相对读数都能出现。

出现的四组也必须等大。任选两组中的代表 $u,v$，给第一组的每份填法都加上 $u+v$，恰好将它送往第二组。这个操作做两次回到原处。结合上一节，得到

$$|K_x|=4|P_x(e)|.$$

对同一个 $x$ 换成任何另一条可留下的单个错误 $j$，同样有 $|P_x(j)|=|P_x(e)|$。固定 $x$ 很重要。换一张第一份记录，分量数就可能变化。

**这给出了假想反例必须满足的等式。** 单凭等式尚不能推出不存在反例。普通可着色图上也会出现正好四分之一的情况。运行 `python cut_demo.py`，五角双锥的十组 $(x,e)$ 有 $|K_x|=8$、$|P_x(e)|=2$，整图仍有 120 种合法填法。检查一种局部方案失败不能否定全图的其他选择。

## 在 Lean 里查什么

|步骤|源码|
|---|---|
|单个错误与改变坐标|[one_left](RimProbeCutMiss.lean)、[one_bad](RimProbeCutContract.lean)、[cut_repair](RimProbeCutFix.lean)|
|对称差与失误转移|[change](RimProbeCutChange.lean)、[move、finish](RimProbeCutSlide.lean)、[unavoidable](RimProbeCutStuck.lean)、[side](RimProbeCutSide.lean)|
|合并时损失的两分|[邻点计数](RimProbeCutTips.lean)、[合并](RimProbeCutCollapse.lean)、[损失界](RimProbeCutLoss.lean)、[opposite](RimProbeCutOpposite.lean)|
|一条边和两个侧点|[还原顶点](RimProbeCutNames.lean)、[交换一侧](RimProbeCutTurn.lean)、[独立指定](RimProbeCutControl.lean)、[达标判别](RimProbeCutReach.lean)、[两份都达标](RimProbeCutPartner.lean)、[chosen](RimProbeCutPicked.lean)|
|四组等大|[固定开关](RimProbeCutKernel.lean)、[平移](RimProbeCutHinge.lean)、[分组](RimProbeCutEqual.lean)、[四组非空](RimProbeCutFull.lean)、[双 1 对应达标](RimProbeCutBest.lean)、[equal_four、equal_choices](RimProbeCutMultiplicity.lean)|
