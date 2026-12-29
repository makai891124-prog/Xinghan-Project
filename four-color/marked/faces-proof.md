# 从五个三进制数到六个面，再从六个面走回来

[手算例子](faces.md) · [交互](faces.html) · [双向算法](faces.py) · [独立检查](check_faces.py)

## 一　实际的读数

沿用[立方体记忆](listen-proof.md)的 $(R,A,B,C,D)$。$R=2$。$A,B,C,D$ 都取 $0,1,2$，任意组合都有真实的九条边旧表，`fill` 是一个显式右逆。八十一个编号计的是记忆，许多不同旧表能写成同一记忆。以下所有问题都在副本上做。

把不同写成 1，相同写成 0，记为 $\phi_i(t)=[t\ne i]$。符号 $\oplus$ 表示相加后只取奇偶。让 $u_0=B,u_2=C,u_1=D$。依次给 0、2、1 三个方向配上左右、上下、外内两面，每对的第一个面用下标 0，第二个面用下标 1。定义

$$
m_i=\phi_i(u_i),\qquad Y_i=\phi_i(A)\oplus\phi_i(B)\oplus\phi_i(C)\oplus\phi_i(D).
$$

三个 $Y_i$ 异或为 0，因为每个数字对三个方向恰好贡献两次 1。于是存在面表 $F$ 满足

$$
F(i,0)\oplus F(i,1)=m_i,\qquad F(j,0)\oplus F(k,0)=Y_i
$$

其中 $i,j,k$ 互不相同。可取左、上、外依次为 $0,Y_1,Y_2$，另外三面用 $m$ 补出。两份满足条件的面表至多相差一次整表翻转。见 [Screen](../Lean/FifteenFacesScreen.lean) 和 [View](../Lean/FifteenFacesView.lean)。

为什么它能回答原来的问题？按[四位比较](hear-proof.md)，同组题用四个盲点与旧表四位逐位比较，取不同处总数的奇偶。对连接 $(j,s)$ 与 $(k,t)$ 的边，先从四个盲点都为 $i$ 开始。若 $s=1$，把 $u_j$ 所在的盲点从 $i$ 换成余下的 $k$。若 $t=1$，把 $u_k$ 所在的盲点从 $i$ 换成余下的 $j$。这是具体十二条线的位置约定，在 [Wire](../Lean/FifteenFacesWire.lean) 的 `to_loc` 逐条接回原图。

用 $\phi_i(v)\oplus\phi_k(v)=\phi_j(v)$，答案恰为

$$
Y_i\oplus s\,m_j\oplus t\,m_k=F(j,s)\oplus F(k,t).
$$

所以读数是面间差。[Border](../Lean/FifteenFacesBorder.lean) 的 `edge_read` 核对这个恒等式，[Gauge](../Lean/FifteenFacesGauge.lean) 与 [Record](../Lean/FifteenFacesRecord.lean) 核对全部同答的充要条件。

## 二　任意写下六个面，能有几份记忆

由面表读出 $m_i$ 和 $Y_i$。$m_i=1$ 表示这一对相对面不同。称这样的方向为变化方向。三条 $Y$ 方程只需满足两条。

**至少两个变化方向 $i,j$。** 任取 $A$，再任取满足 $\phi_k(u_k)=m_k$ 的 $u_k$。用第 $i$ 条方程确定 $\phi_i(u_j)$。因为 $u_j\ne j$，它只能在 $i,k$ 中选，知道这一位就能唯一选出。对称地用第 $j$ 条方程选出 $u_i$。若 $m_k=0$ 有三份记忆，否则六份。见 [Solve](../Lean/FifteenFacesSolve.lean) 与 [Double](../Lean/FifteenFacesDouble.lean)。

**只有 $i$ 变化。** 有 $u_j=j,u_k=k$。第 $i$ 条方程给 $\phi_i(A)=1\oplus Y_i$。确定 $A$ 后第 $j$ 条方程就能确定 $u_i$。因此 $Y_i=0$ 时有两份，$Y_i=1$ 时一份。见 [One](../Lean/FifteenFacesOne.lean)。

**没有变化方向。** 三个 $u_i$ 都是 $i$。此时 $Y_i=\phi_i(A)$。非常值面表的三个 $Y$ 恰有一个为零，它的下标就是 $A$。常值面表没有解。见 [Plain](../Lean/FifteenFacesPlain.lean)。

[Count](../Lean/FifteenFacesCount.lean)、[Fibers](../Lean/FifteenFacesFibers.lean) 将解的个数接回原来的整数求和。[Cover](../Lean/FifteenFacesCover.lean) 与 [Record](../Lean/FifteenFacesRecord.lean) 给出可实现性及去掉常值后的五位编号。

**怎样数出 31 张的分布。** 下面这一步是手算。固定左面为零，指定哪几个方向变化，上面和外面仍各有两种填法，所以每个 $m$ 给四张表。三处变化给四张六人表。两处变化有三个选择，给十二张三人表。一处变化有三个选择，各有两张 $Y_i=0$、两张 $Y_i=1$，给六张两人表和六张一人表。零处变化去掉全零，再给三张一人表。按人数加权恰得 81。

## 三　只问一部分边

把每个面当作一个点，每问一条边就连起它两面的两个点。这是立方体的对偶图。沿已问的边传播面号，沿闭路的回答异或为零。这里从实际输入出发，传播一定一致。

若图连通，所有已问的回答足以把各面相对于左面写出，且全灭不可能。若不连通，取一个分量的指示函数 $H$。所有已问的边在 $H$ 下全灭，$H$ 非常值，故有真输入。还要证明不能总还原全部。挑两个不同且 $H$ 取值相同的面 $a,b$，把只在 $a$ 取 1 的面表记为 $G$。$G$ 与 $G\oplus H$ 在 $a,b$ 上的值都彼此不同，因而都有真输入。它们对已问处同答，对全部边却不同答。见 [Walk](../Lean/FifteenFacesWalk.lean) 的 `exact_hit` 和 [Extend](../Lean/FifteenFacesExtend.lean) 的 `exact_see`。

也能进一步手算。若已问的答案来自真输入，图有 $c$ 个连通分量，固定左面后，各块独立翻号给 $2^{c-1}$ 种补全。已问处全灭时须再减一，排除常值。这个公式计的是完整单点答卷，不同答卷背后的记忆数另算。它解释了为何 $c=2$ 时，有亮和全灭恰好差一张。

[Five](../Lean/FifteenFacesFive.lean) 的 `minimal` 把五问下界写成信息量证明。连通时连常值表也能与其余表分开，故要容纳 32 种写法。取 1、2、3、7、11 即能做到。[Actual](../Lean/FifteenFacesActual.lean) 接回真实旧表。[Hunt](../Lean/FifteenFacesHunt.lean) 的 `real_fifth` 处理可听回答再选择的任意有限策略。只须规定沿全灭分支每次仅添一点。若总能见亮，就存在一份真输入能走到第五问，头四问都灭。`short_plan` 给出五问上界。即使要自适应还原整张答卷，四问也最多分出十六种，少于三十一种。

## 四　复算

在本目录执行

```text
python -B faces.py 010100
python -B check_faces.py
python -B check_faces.py --lean
```

最后一行须先在 [Lean 工程](../Lean/) 完成构建。第一行返回 92、122、134 号及对应旧表。第二行先在原始立方体的 24 份边标号上直接对每个编号的十二道题求和，再对 64 种面表运行逆算法。还逐一比较 4,096 种边集的连通、见亮、能否还原三个条件，对每个不连通的边集实际造一份全灭输入。五至十二条边的连通选法分别为 384、740、744、489、220、66、12、1，合计 2,656。第三行再读 Lean 的 81 份记录与 32 份重数。程序检查与一般推理分开，证明没有把这些选边作为分类表输入。

六面是这张网的真实六面，二值是所选读法产生的关系。把平面图随意换成另一张网，第二节的逆构造就需要重新证明。在一般平面图上，满足局部关系不自动保证存在一份原始点表。
