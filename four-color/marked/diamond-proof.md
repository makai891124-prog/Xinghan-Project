# 菱形环的全部非零点表与最小总费用

[手算](diamond.md) · [逐项复算](diamond-checks.md) · [交互](diamond.html) · [读数的定义](branch-proof.md)

## 同一张有限图

固定 $m=n+1\ge1$。段号从 $n$ 递减到 0。第 $i$ 段由四个三端口组成，记 $j=i-1\bmod m$。省略本段内部边的下标，四个三元组为

$$(A,B,P_i),\quad (A,C,Z),\quad (B,D,Z),\quad(C,D,P_j).$$

本段有五条内部边，另向本段计入一条左接线 $P_i$。右接线 $P_j$ 是下一段的左接线。段数为 1 时，两端共用同一条边。每个边名共出现两次，去重后是 $6m$ 条边。下文 $d_e$ 是标记的非负点数，可以取 0、1、2。更多点按模三约去，不会使最优费用更小。

画法给出连通简单平面图。取 $m$ 个从左到右不相交的矩形，在各自内部画一个带竖直中线的菱形，相邻尖角在空隙间用水平线连接，最右与最左的空端向外绕行到全部矩形下方再相连。每个菱形连通，接线把所有段连起来。任何内部边都在左或右的三角形上，所有接线同各段上侧的两条斜边围成一个圈。删一条边总有绕行路径。Lean 形式化的是三端口表、各边出现次数、无自环和覆盖每条边的偶子图，平面画法及连通性的几何说明留在这里。

## 第一次合并只看五条内部边

取 $K=\mathbb F_2[\omega]/(\omega^2+\omega+1)$，三个非零元素为 $1,\omega,\omega^2$。用 $\chi(a)=\omega^a$，指数在 $\mathbb Z/3$ 中计算。相容条件是在同一端口的三个非零元素相加为零，等价于三个指数两两不同。在形变参数 $(0,0,1)$ 的恒等回返，固定点表的每份相容记录 $c$ 贡献 $\prod_e\chi(d_e c_e)$，用域内加法求和。

设 $P_i,P_j$ 的指数为 $x,y$。左端的另外两项只能是 $x+t,x-t$，其中 $t=1$ 或 $-1$。上端约束使 $C,Z$ 为 $x-t,x$ 的某一排列，下端使 $D,Z$ 为 $x+t,x$ 的某一排列。它们共用 $Z$，故 $Z$ 必为 $x$。于是 $A=D=x+t,\ B=C=x-t$，右端强制 $y=x$。反向代入也成立。这里没有挑出一份全图着色作输入。

令 $h_i$ 为五条内部边上的点数和，$s_i=d_A-d_B-d_C+d_D$。只把这五条边上的变量消去，得到外线函数

$$T_i(x,y)=[x=y]\chi(h_i x)\big(\chi(s_i)+\chi(-s_i)\big)
=[x=y][s_i\ne0\bmod3]\chi(h_i x).$$

最后一步用了 $1+1=0$ 和 $\omega+\omega^2=1$。外部记录在这两种内部求和中被原样保留。若某内边名还被其他段使用，单独消去就未必合法。这里用边名清单证明了独立性。接线上的点还没算进去。

## 第二次合并只看共用接线

把各段的函数相乘。一旦有某段 $s_i=0$，全式为零。其余时候，全部接线必须取同一指数 $x$。令 $H=\sum_e d_e$，每条真实边只算一次，补上所有接线的权重后

$$Z_G(d)=\left(\prod_i[s_i\ne0\bmod3]\right)\sum_{x=0}^2\omega^{Hx}
=\left(\prod_i[s_i\ne0\bmod3]\right)[3\mid H].$$

这里 $3\mid H$ 时，三份 1 在特征二的域里加起来为 1。否则三个不同非零域元之和为零。两个判据联合起来是**充要条件**。

## 最少点数可以无界增长

每段 $s_i\ne0$ 至少要在该段的一条斜边上放一点，各段不共用斜边。所以下界是满足 $3\mid H$ 且 $H\ge m$ 的最小整数 $3\lceil m/3\rceil$。给每段的 A 放一点，若还需补点，依次在 $Z_0,P_0$ 上各放一点即可。这个构造从段数出发，不依赖预定着色，也不需要顺次搜索中间的点表。允许同一条边放两点时不能再降低费用。

从而即便限制到连通简单无桥平面三价图，也没有一个与图无关的常数能够限制这种标记的最小总费用。这个无界性对选取不同封口、改变求值参数、用线性组合代替单份点表等策略没有给出下界。

## 任意亮表可以恢复自己的参数

对每段独立选择 $s_i\in\{1,2\}$ 和四个剩余类 $d_B,d_C,d_D,d_Z$，另选 $d_{P_i}$（$1\le i<m$）。取

$$d_A=s_i+d_B+d_C-d_D,\qquad d_{P_0}=-\sum_{e\ne P_0}d_e\quad\bmod3.$$

解码时保留这些自由坐标，计算每段 $s_i$。直接代入证明两个方向互逆。若把 $d$ 看成全体形式边名上的函数，需要约定图外为零。由双射按乘法原理得到以下计数。

|对象|数量|
|---|---:|
|相容指数记录|$3\cdot2^m$|
|全部候选点表|$3^{6m}$|
|非零点表|$2^m3^{5m-1}=486^m/3$|
|非零占比|$(2/3)^m/3$|

最后一个数趋于零。同时这批图都能直接给出最省的点表。均匀盲抽一份点表的成功率，不能单独说明构造问题的难度。

## 各种费用的准确份数

本节是双射之后的纸笔推论，并在[程序](diamond.py)中独立复算。设 $u=1+T+T^2$。一对正号斜边的和按模三分开，对应费用多项式依次为 $1+2T^3, 2T+T^4, 3T^2$。负号另一对也一样。若两对余数相同就相消。还要把中线和左接线算进去，一段满足局部条件的多项式为

$$F(T)=u^2\left(u^4-(1+2T^3)^2-(2T+T^4)^2-(3T^2)^2\right).$$

这里的系数在普通整数里计数。从 $F(T)^m$ 中只保留次数能被 3 整除的项，恰是全部费用分布。$F(T)$ 开头三项是 $4T+14T^2+36T^3$。最低项只需要从每段一颗点开始，再分配不超过两颗多出来的点。令 $p=(-m)\bmod3$，最优点表的数目为

- $p=0$ 时是 $4^m$。
- $p=1$ 时是 $14m\,4^{m-1}$。
- $p=2$ 时是 $36m\,4^{m-1}+14^2\binom m2\,4^{m-2}$。若 $m=1$，后一项按没有两段可选计为零。

## Lean 4 从哪里读

以下各条属于 `Xinghan.Marked.Diamond`。索引和依赖分别在[声明表](../checks/proofs.tsv)和[公理表](../checks/axioms.tsv)。

|环节|主入口|
|---|---|
|有限坐标上的分步求和与单份权重|[nested、pull](../Lean/FifteenDiamondSlice.lean) · [hit_weight](../Lean/FifteenDiamondSpike.lean)|
|段内两种记录、符号和相加|[proper_tile](../Lean/FifteenDiamondTile.lean) · [pair_value](../Lean/FifteenDiamondDirection.lean) · [port_value](../Lean/FifteenDiamondPort.lean)|
|真实边名与偶子图|[ring](../Lean/FifteenDiamondChain.lean) · [twice、bridgeless](../Lean/FifteenDiamondGraph.lean)|
|替换、合并和检验|[replace、on_ports](../Lean/FifteenDiamondProduct.lean) · [uniform](../Lean/FifteenDiamondFlat.lean) · [three_columns](../Lean/FifteenDiamondThree.lean) · [criterion、detects](../Lean/FifteenDiamondLaw.lean)|
|全局下界和最省构造|[lower](../Lean/FifteenDiamondCost.lean) · [exact_minimum](../Lean/FifteenDiamondPlace.lean)|
|所有亮表的双射|[Code](../Lean/FifteenDiamondCode.lean) · [recover](../Lean/FifteenDiamondChecksum.lean) · [complete、unique_code](../Lean/FifteenDiamondAll.lean)|

Lean 中 `ring n` 表示 $n+1$ 段。段内三色互异的基础事实只对三个域指数作常数规模的运算。段数、点表和外部函数的结论为全称命题，证明没有调用图分类表。一般平面图的存在性仍需另证。
