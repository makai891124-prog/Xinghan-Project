# 三线切口上的完整响应与全局最低费用

[看例子](triple.md) · [实际程序](triple.py) · [复核记录](triple-checks.md) · [点表读数](branch-proof.md)

下文是一个已给定三边切口的拼接定理。端口、读数、费用、筛选、实际输出的最优性都列入 [Lean 工程](../Lean/Study.lean)。对象是形变参数 $(0,0,1)$ 的恒等回返。它既不涵盖任意闭泡沫，也没有从无桥平面性推出存在性。

## 哪些名字代表同一条真实边

有序三元组 $v=(p_0,p_1,p_2)$ 给出三条不同的共用边。设左边的三端口表为 $f$，内部边名表为 $S$。要求 $S$ 与三个 $p_i$ 合起来无重复，$f$ 的端口多重集恰为两份 $S$ 和一份 $v$。右边 $g$ 与 $T$ 同样，$S,T$ 不相交。共用边的次序在全篇固定。允许某一半只有一个顶点。

取 $K=\mathbb F_4$，$\chi(x)=\omega^x$，$x$ 属于 $\mathbb Z/3$。以下域内相加是异或，指数相加取模三，点数费用是在自然数中相加。对固定内部点表 $d$，记

$$T_{f,d}(c)=\sum_{u\in(\mathbb Z/3)^S}
 [\text{按 }u\text{ 和外部 }c\text{ 通过 }f\text{ 的全部顶点}]
 \prod_{e\in S}\chi(d_e u_e).$$

只有外部 $c$ 在 $v$ 上的三个坐标有意义，内部边上两次出现的指数取自同一份 $u$。三根共用边的点在这个函数中尚未计算。

## 一次标准输入足以恢复全部 27 个坐标

将各顶点的三项域内和相加，每条内部边的两次贡献互相抵消，故 $\chi(c_0)+\chi(c_1)+\chi(c_2)=0$。若不满足，读数必为零。满足者恰有六种，唯一写成

$$(c_0,c_1,c_2)=(x,x+h,x-h),\quad h\in\{1,-1\}.$$

令 $R=\sum_{e\in S}d_e\bmod3$，$U=T_{f,d}(0,1,2)$。对每个内部指数也平移 $x$，相容性不变，权重整体乘 $\chi(Rx)$。同时把所有指数取负则保留相容性，使权重平方。在特征二中，和的平方等于各项平方之和。得到

$$T_{f,d}(x,x+h,x-h)=
\chi(Rx)\begin{cases}U&h=1,\\U^2&h=-1.\end{cases}$$

因此只会出现零表，或 $(R,J)$ 所指定的九种表，后一种满足 $U=\chi(J)$，在六个有效坐标的值为 $\chi(Rx+Jh)$。这一步没有设定全图已经存在着色。若 $U=0$，这个内部点表在任意外接方式下一定消失。读数为零本身可能来自多份合法记录相消。

## 三条共用边如何接回去

左右都活时记两种响应为 $(R_L,J_L),(R_R,J_R)$，共用边的三个点数为 $a,b,c$。同一三元组要供左右两边读取。该处的乘法权为

$$\chi(ax+b(x+h)+c(x-h))=\chi((a+b+c)x+(b-c)h).$$

一次有限和即可关闭切口。将同一组 $x,h$ 上的两侧贡献与该权相乘，合计

$$Z=\sum_{x=0}^2\sum_{h=\pm1}\chi(Ax+Bh),$$

其中 $A=R_L+R_R+a+b+c$，$B=J_L+J_R+b-c$。三个起点的和在 $A=0$ 时为 1，否则为 0。两种方向的和在 $B\ne0$ 时为 1，否则为 0。所以

$$Z=[A=0][B\ne0].$$

若某侧为零表，$Z=0$。令 $R=R_L+R_R$，$J=J_L+J_R$。两边活时，直接取

$$(a,b,c)=\begin{cases}(-R-1,1,0)&J=0,\\(-R,0,0)&J\ne0.\end{cases}$$

坐标用 0、1、2 的代表。必有 $Z=1$。于是存在一份亮表恰好等价于两侧在统一参考输入下各有一份内部非零点表。无需先验的合法指数记录。将合法记录集合转换为求和只是证明过程的一部分。

## 为什么只用同价备选就能达到全局最小

令两侧在参考输入下有非零值的内部最低费用分别为 $l,r$，$N=l+r$。令 $I_L,I_R$ 为各自在相应最低费用上出现的相位集合。若某一侧没有非零点表直接报告失败。其余情形定义

$$D=[3\mid N\ \text{且对所有}\ i\in I_L,\ j\in I_R,\ i+j=0].$$

那么整图的最低总点数是

$$3\lceil N/3\rceil+3D.$$

下界来自每侧不能低于自己的最低费用，且 $Z\ne0$ 强制总费用为 3 的倍数。若 $D=1$，等于 $N$ 必须使用两份最低费用的内部点表，且三根共用线上都不能有点。这样 $B=0$，故下界再加三。上界由上节的显式选择给出。

筛选时每边任取一个最低价相位。若几个相位都能达到最低价，就再任取一个不同的相位。首选的相位和若为零，任一侧换成自己的同价异相备选就一定打破这个等式。两边都没有备选时才有必要在 $3\mid N$ 的格子中补三点。整个论证以两边的内部费用**先分别取最小**为前提。同价放法不一定需要保留全部相位，下一段给出只问两次的做法。

## 第二个问题为什么也能安全地在线性消元后提出

用[一般费用算法](branch-proof.md)在每一侧处理内部边。三根外线留到最后不封。这一步的候选是实名点表，带费用和当前整行响应。消元保存每个线性问题的最小非零回答费用。先问

$$F(T)=T(0,1,2).$$

若没有非零回答就停止。取最便宜的非零回答 $u$，在**同一批保留行**上再问

$$G_u(T)=T(0,2,1)+u\,T(0,1,2).$$

固定 $u$ 后，这仍是对整行的 $K$ 线性函数。对一份真实响应 $T$ 令 $z=F(T)$，镜像公式给出 $G_u(T)=z^2+uz=z(z+u)$。恰在 $z\ne0$ 且 $z\ne u$ 时非零。直接声称平方映射是 $K$ 线性会错。这里选择第二个外线输入作为线性坐标，能在实际行上得到所需的平方。

第二问如果能以同价取得非零回答，就有备选。若第二问全灭或更贵，原全部点表在最低价上都没有别的相位。这把一个依赖第一问结果的追问合法地交给同一批筛后的候选。没有重算前半图。

## 可逐层查的形式化入口

以下均在 `Xinghan.Marked.Triple`，定理和公理索引分别见[声明表](../checks/proofs.tsv)和[依赖表](../checks/axioms.tsv)。

|目标|Lean 路径|
|---|---|
|三条实边、其余内部出现两次、消去后只看外边|[Patch、exits、Patch.same](../Lean/FifteenTripleCut.lean)|
|旋转、反向、参考架、封闭形|[slide_by、reflect](../Lean/FifteenTripleAction.lean) · [value](../Lean/FifteenTripleFrame.lean) · [formula](../Lean/FifteenTripleMode.lean)|
|六项求和、两表相乘、外线点只计一次|[six、traced](../Lean/FifteenTripleSum.lean) · [bare_trace、combined](../Lean/FifteenTripleResponse.lean) · [observe](../Lean/FifteenTripleShift.lean)|
|左右两块及全部实际边名|[Join、together、glue_live](../Lean/FifteenTripleJoin.lean) · [joinDots、Join.price](../Lean/FifteenTriplePlace.lean)|
|构造、非零性分解、最低费用|[tip、build](../Lean/FifteenTripleRepair.lean) · [existence、base_bound](../Lean/FifteenTripleFloor.lean) · [no_gain、exact_cost、no_overpay](../Lean/FifteenTripleTie.lean)|
|有三个未封口的实际执行顺序|[watch、setup](../Lean/FifteenTripleOpen.lean) · [current_eq、stored、retained_open](../Lean/FifteenTripleRun.lean)|
|两问与同价备选|[picked、absent](../Lean/FifteenTriplePick.lean) · [ask_linear、asks_for](../Lean/FifteenTripleSecond.lean) · [report_spec](../Lean/FifteenTripleTable.lean)|
|拼接和最终保证|[selectPair、two_enough](../Lean/FifteenTriplePair.lean) · [cutSolve、solves、verified](../Lean/FifteenTripleSolve.lean)|

`cutSolve f g v` 的实际输入只有两张三端口表与外边名。其规范要求满足 `Join`。输出 `some d` 时核验全局最省且读数为 1，输出 `none` 时每一个点表读数都为零。Lean 定理通过 `base_bound`、`no_gain`、`exact_cost` 和 `two_enough` 分情形给出上面的费用公式，$D$ 是这里用于书写的指示量。

每个切口只交接一至两份最低价方案这一界，描述的是**左右计算完后的选择数量**。保留一份点表仍然要能找回内部边的每个点数。中途的列数仍会随最大切口宽度指数增长。该推导不依赖可约图分类，也未证明在无桥平面三价图上一定避开失败分支。
