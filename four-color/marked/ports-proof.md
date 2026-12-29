# 三价网的独立转向、点数上界与剩余覆盖

[动手](ports.html) · [手算](ports.md) · [程序](ports.py) · [独立对照](check_ports.py) · [声明表](../checks/proofs.tsv)

## 结论的范围

输入 $f$ 是有边的有限连通三价网。每个顶点是一行有序三元组，每个实边名在全表恰出现两次。允许平行边、重复的行、自环。循环无顶点的分支不在这项结论内。我们不假设平面性或无桥性。

令 $n=|V|,\ m=|E|=3n/2$。边赋值 $x\in\mathbb F_3^E$，顶点 $v=(a,b,c)$，定义

$$
s_v(x)=x_a+x_b+x_c,\qquad t_v(x)=x_a-x_b,\qquad H=\bigcap_v\ker s_v .
$$

在 $H$ 中，$t_v=0$ 等价于三边相同。故合法三边着色就是 $x\in H$ 且每个 $t_v(x)\ne0$。三值域 $\mathbb F_3$ 用于非零颜色的指数，以下读数在特征二的四元素域 $\mathbb F_4$ 中相加。两个加法不同。

`Joined` 表示顶点内处处同值的任意边表在全图上恒定。这是连通性的代数写法。若有两个带边分量，可以分别在其上赋不同的常数。反过来，沿共享边传播局部等值即可。`Banks` 表示行能置换成两堆，各自的边表没有重复，两张边表互为排列。这就是每条边两端分属两堆的二分条件。形式化使用这两个明确的谓词，不调用一个隐含的平面嵌入。

程序从全表选出 $B$。用 $k=|B|$ 表示保留的顶点数。名空间 `Xinghan.Marked.Ports` 下的 [exact_two、minimum、two_budgets](../Lean/FifteenPortsExact.lean) 和 [dual_control、cover_iff](../Lean/FifteenPortsControl.lean) 联合给出下列结论。

* $k=n/2$ 当且仅当 `Banks`，否则 $k=n/2-1$。在 $H$ 上能决定全部转向的任何顶点清单都至少有 $k$ 项。即使决定规则不要求线性，零读数也必须决定全部转向为零。
* 选中位置可任意指定三值读数。在 $H$ 上剩余各处转向由此唯一确定。边表只差全图统一加一个常数。
* 根据图构造边上点数 $d_e\in\{0,1,2\}$，$\sum d_e\le3\lceil k/3\rceil$。程序读到 1 当且仅当图可三边着色。`Banks` 成立时保证读到 1。对另一档还缺一般的存在性证明。
* 有无非零读数等价于能否找到一组入选转向的正负号，让所有未选位置的转向非零。把每个未选位置对应的零集合并起来，恰好覆盖整个符号立方时，全部清单失败。

这些结论涉及固定的 $K\times S^1$，代入 $E_1=E_2=0,E_3=1$。根据 [Khovanov–Robert 定理 2.17](https://arxiv.org/pdf/1808.09662#page=13)，点数还控制求值多项式的分次。[原点和其他封口](signals.md)必须单独处理。有限表的代数、预算、程序等价已在 Lean 核验。泡沫的拓扑定义和该文献中的多项式性没有在本节重建。

## 一　先让整图决定观察位置

按边取单位列，每一列记录一次可能的变化。依次加入各顶点的条件 $s_v=0$，接下来顺次考察 $t_v$。对于线性读数 $h$，若有一列 $y$ 满足 $h(y)\ne0$，将每列 $x$ 更新为

$$
x-h(x)h(y)y .
$$

因为 $h(y)^2=1$，更新后 $h$ 归零，以前消去的条件仍然成立，而新条件原先为零的变化原样保留。若没有这样的列，$h$ 就是此前条件的推论。只在第二阶段遇到能拨动的 $t_v$ 时记下 $v$。

形式化直接维护对偶性质，任意只读实边的线性式若在当前各列上消失，也在所有合规变化上消失。把待测线性式和这一步投影复合即可归纳。见 [Columns](../Lean/FifteenPortsColumns.lean)、[Project](../Lean/FifteenPortsProject.lean)、[Reduce](../Lean/FifteenPortsReduce.lean)、[Elect](../Lean/FifteenPortsElect.lean)。

反向设置读数时，设 $x$ 是已经设置好的边表，$t=t_v$，要把转向改成 $i$。用当初保留的见证 $y$ 代入

$$
x+(i-t(x))t(y)y .
$$

新读数等于 $i$，已设置者不动。[tune_all](../Lean/FifteenPortsFit.lean) 保证任意三值都能写入。若两份表的已选读数一致，差表落在所有转向核内。因此处处三边同值，由连通性只剩整体平移。[trial_back](../Lean/FifteenPortsControl.lean) 将此结论用于合法着色。

## 二　为什么恰好只有两个数

线性读数能独立指定，意味着 $m$ 位三字母输入至少能写出全部输出词。反向若能根据一组读数复原每种输入，输出词数至少等于输入词数。这两个计数论证见 [Size](../Lean/FifteenPortsSize.lean)、[Room](../Lean/FifteenPortsRoom.lean)。它们不要求执行消元程序时枚举所有词。

**上界。** 从任一顶点出发。已取的顶点和剩余顶点都非空时，必有一条跨界边。否则两边各填不同常数就违背连通。将此边另一端的顶点移到已取侧。该边在这个顶点只出现一次，在后面剩余的顶点中一次也不出现。从末端倒推，除了起点的 $n-1$ 个三边和可以独立指定。见 [Cut](../Lean/FifteenPortsCut.lean) 和 [Tree](../Lean/FifteenPortsTree.lean)。

每个新选转向都有一个见证，在全部三边和及此前入选转向上为零。因此再加上 $k$ 个转向仍可以独立指定。最后，常值边表使所有这些读数为零，可以再独立指定一条实边。得到 $n-1+k+1\le m$，即 $k\le n/2$。[Half](../Lean/FifteenPortsHalf.lean) 给出形式化。

如果所有 $n$ 个三边和都能独立指定，同理 $n+k+1\le m$，于是 $k\le n/2-1$。若它们不能独立指定，就有非平凡关系，系数只有 $0,+1,-1$。将正、负、零系数顶点分入 $U,V,Z$。两侧三边和在任意边表上相等。对一条边代入单位列，其在 $U,V$ 的出现次数模三相等。每个次数不超过二，所以在整数里也相等。若出现，两侧各一次。于是 $Z$ 与其他两堆没有共享边。连通性和非平凡性迫使 $Z$ 为空。这正是 `Banks`。[Depend](../Lean/FifteenPortsDepend.lean) 和 [Split](../Lean/FifteenPortsSplit.lean) 逐行提取关系，[Banks](../Lean/FifteenPortsBanks.lean) 把同余提升成整数相等。

**下界。** 任取一份能决定全部转向的清单 $C$。记录任意边表的 $n$ 个三边和、$C$ 的转向和一条参考边的值。两表同记录，差表就在 $H$ 内，全部转向为零，参考边相等又消掉了最后的常数。所以 $m\le n+|C|+1$，即 $|C|\ge n/2-1$。若 `Banks` 成立，一侧三边和总和等于另一侧，删去任意一侧的一项仍能复原。于是 $m\le n-1+|C|+1$，即 $|C|\ge n/2$。上下相合。[Equal](../Lean/FifteenPortsEqual.lean) 与 [Exact](../Lean/FifteenPortsExact.lean) 核对最少性。

两岸各自没有重复的边，自环不可能出现。逐边找两侧主人即得到 [Bipartite](../Lean/FifteenBipartite.lean) 所需的端口见证。[bank_success](../Lean/FifteenPortsSides.lean) 因而无条件保证程序点亮。这一步用到了已经证明的二分三价图结论。

## 三　把一项转向判断换成一次放点

令 $\omega^2+\omega+1=0$。$1,\omega,\omega^2$ 是四元素域的三个非零元素。对顶点前两个端口 $a,b$，写 $\delta(y)=y_b-y_a=-t_v(y)$。注意这个负号。指定目标方向 $j$ 和点数 $q$，均取非零三值。对任一合法 $y$，

$$
[\delta(y)=j]\,\omega^{q y_a}
=\omega^{q y_b}+\omega^{-qj}\omega^{q y_a}.
$$

若方向相反，右边两项相同，域中相加为零。若同向，提出 $\omega^{q y_a}$，括号内是 $\omega^{qj}+\omega^{-qj}=1$。于是一次筛方向就是两个单边放点实验的线性组合。见 [Gate](../Lean/FifteenPortsGate.lean)。

对 $B$ 各取一项，初始权重都是 1。若总数不是三的倍数，在一个已选位置再取一项，权重为 1 或 2，刚好补齐。零项时不用补。假设有合法 $x$，纸上以它的方向为目标相乘，再对所有合法 $y$ 相加。只有与 $x$ 在入选转向上一致的三份统一平移留下。总权重被三整除，所以三份贡献完全相同且非零。特征二下三份相加仍等于一份。

将乘积展开，每份清单只在每项的两个真实端口中选一个。若所有清单的形变读数都为零，线性组合也只能为零，矛盾。目标 $x$ 只用于存在性推导。清单族及查询次序均与 $x$ 无关。重复在同一边落点时取模三，实际点数只会下降。[Filter](../Lean/FifteenPortsFilter.lean)、[Orbit](../Lean/FifteenPortsOrbit.lean)、[Expand](../Lean/FifteenPortsExpand.lean)、[Select](../Lean/FifteenPortsSelect.lean)、[Budget](../Lean/FifteenPortsBudget.lean) 给出各步。

上限 $3\lceil k/3\rceil$ 对两岸图是 $3\lfloor(n+5)/6\rfloor$，其余为 $3\lfloor(n+3)/6\rfloor$。若还满足 `NoLoop`、`NoBridge` 和 `NoTheta` 且确有合法着色，已有的 `cheapest_thin` 可把存在性转成不增加点数、每边至多一点的最轻方案。`run` 本身可能在一边放两点。三条平行边的例子正好解释限制。

## 四　还缺的那一步

令 $T_v$ 是按 `fit` 写入入选值后，未选顶点 $v$ 的转向。它是同一组变量的三值线性式。若看成独立的不同图，就会丢掉这些线性式共享的列。程序失败的精确条件是

$$
\{+1,-1\}^k=\bigcup_{v\notin B}\{u:T_v(u)=0\}.
$$

[cover_iff](../Lean/FifteenPortsControl.lean) 以布尔符号函数表述等价关系。程序只在入选行上读这个函数。重复出现完全相同的行不可能同时被选，因为后一次消元时已经看不到该转向的变化。上式可用 $k$ 个独立选择书写。

对所有无桥平面三价网证明右侧不能覆盖左侧，需要额外使用平面嵌入。一般线性条件、维数和非空三价性并不足够。没有得到新的无分类四色证明。也没有将点数界转成运行时间界。

## 五　复核入口

```sh
python -B ports.py
python -B ports.py --sample cube --json
python -B ports.py --graph graph.json
python -B check_ports.py
```

`graph.json` 只需一个三元数组的列表，边号从 0 连续编号，每条出现两次。最小例为 `[[0,1,2],[0,1,2]]`。脚本使用 [probe.py](probe.py) 的稀疏频率表查询。最坏有 $2^{k+1}$ 份端口选择，每次读数还需计算或查询投影表。`leaf` 是首次命中的序号，失败时为清单总数。`spent` 表示返回点表有多少点，失败的点表不构成证书。

Lean 主工程建好后运行 `python -B check_ports.py --lean`。执行版 [Lazy](../Lean/FifteenPortsLazy.lean) 对按需更新给出 `query_match`，[Cache](../Lean/FifteenPortsCache.lean) 缓存边列，[Run](../Lean/FifteenPortsRun.lean) 用 `play_eq`、`run_eq` 核对优化前后逐项相等。执行等价的证明不依赖计时。
