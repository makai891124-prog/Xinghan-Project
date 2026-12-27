# 两个十步窗口相差五步，能不能一起回到原分组？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [续篇 · 四组双色路](cross-forest.md) · [可改动三份读数的交互图](fifteen.html) · [推演总览](two-halvings.md) · [控制位回返与五道切口](ad-return.md) · [Lean 总入口](Lean/Study.lean)

把首次碰到出口之前的五次检查及边界复位记为一轮 $F$。用 $M(d)$ 记实现 $d$ 在每个顶点的 AD／BC 分组。时间 $0,5,10,15$ 给出同一轨道的四次读数。我们允许同组的顶点改色，允许整条自由分量翻向。

**十五步出口。** 在本项目的固定五圈、有限支撑和边界环和条件下，若

$$
M(F^2d)=M(d),\qquad M(F^3d)=M(Fd),
$$

则前三轮中必有出口。形式上 $F$ 是全函数，只有前一轮全部受阻，才把它的结果当作下一轮的合法起点。[`fifteen_exit`](Lean/ThirteenSignalFlight.lean#L83) 的结论明确给出在哪一轮先遇到出口，以及前面哪些轮受阻。等价的禁形是三轮都受阻，同时四列分组为

$$
P,\quad Q,\quad P,\quad Q.
$$

这里 $P,Q$ 可以相同。无须假设第四轮复原，无须全图只有两个分组，也无须先假设不存在五邻点双重复用。见 [`blocked_pair`](Lean/ThirteenSignalFlight.lean#L59)、[`Shuttle.not_blocked`](Lean/ThirteenSignalApply.lean#L39)、[`Shuttle.double`](Lean/ThirteenSignalApply.lean#L47)。所用的边界条件为 `RimLaw`，有向三角面证书 `Surface` 足以给出它。

## 一　合并和复用到底限制了什么

即使在两段路上沿相反方向经过某个顶点，三轮运行中这个顶点仍只有一份记录。我们把记录压到十一项真假值。在一条边上用两份，在一个三角形上用三份。相邻面共享一条边时，两端的记录原样复用，只改变读边的方向。这样，无须先按路径的交点个数或先后次序拆图。

第一步取两个判定 $g=[AD]$ 与 $p=[A\lor B]$。二者依次为 $11,01,00,10$ 时，对应 $A,B,C,D$。记

$$
D(g,p)=g\land\neg p,\qquad AC(g,p)=(g\leftrightarrow p).
$$

同一个分组出现两次时，另记 $r$ 表示属于包含边界第三席的 AD 连通分量，$q$ 表示第二次读到 $A$ 或 $B$。若 $r$ 成立，则 $g$ 成立且 $p=q$。相邻两点分组相同时，其 $r$ 相同，$p$ 互反且 $q$ 互反。这里根区相同来自同一分组图上的连通性，根区颜色固定来自同一席的固定颜色。详见 [`Phase.stable`](Lean/ThirteenSignalBoth.lean#L29)、[`phase_stable`](Lean/ThirteenSignalPhase.lean#L59)、[`phase_edge`](Lean/ThirteenSignalPhase.lean#L77)、[`root_five15`](Lean/ThirteenSignalFilm.lean#L75)。

每段另保留起点后一步是否读到 $D$。为利用从两头读的对称性，第二对列采用反向记法。把各时刻是否属于 $A,B$ 写作 $\ell_i$，把读到 $D$ 写作 $D_i$。十一项的**固定次序**为

$$
\begin{aligned}
L&=(g,r,p,q,s)=(g_P,r_P,\ell_0,\ell_{10},D_1),\\
R&=(h,b,x,y,u)=(g_Q,r_Q,(\ell_{15}\leftrightarrow r_Q),(\ell_5\leftrightarrow r_Q),D_{11}),\\
t&=D_6 .
\end{aligned}
$$

把 $L,R$ 对调、保留 $t$ 的操作记为 $a\mapsto a^*$。这只是对记录的变换。证明没有假定动力学可以物理逆转。见 [`Shuttle.log`](Lean/ThirteenSignalShuttle.lean#L50)、[`Fifteen.Phase.turn`](Lean/ThirteenSignalPhase.lean#L39)、[`Log.reverse`](Lean/ThirteenSignalBoth.lean#L87)。

## 二　三段共用的约束

令 $X,Y$ 为一段的两个端面读数，$e$ 为中间保留的那一项。三段在对应顺序或反序下读为

| 实际时段 | $X$ | $Y$ | $e$ |
| --- | --- | --- | --- |
| 0 至 5 | $(g,p)$ | $(h,y)$ | $s$ |
| 5 至 10，反读 | $(g,q\leftrightarrow r)$ | $(h,y\leftrightarrow b)$ | $t$ |
| 10 至 15，反读 | $(h,x)$ | $(g,q)$ | $u$ |

按正向看，$X$ 是首时刻，$Y$ 的 $D$ 判定读第四步的 $C$，$AC$ 判定读第四步的 $A$ 或 $D$。原因是最后一步命中与否已由下一列的 AD 根区决定。见 [`front15_read`](Lean/ThirteenSignalRead.lean#L48)、[`back15_read`](Lean/ThirteenSignalRead.lean#L62)、[`Shuttle.middle`](Lean/ThirteenSignalShuttle.lean#L55)。

单点必须满足 $\neg(D(X)\land D(Y))$ 和 $e\Rightarrow AC(X)\land AC(Y)$。一条边的两端在下列每一行都不能同时为真。

$$
\begin{array}{c|l}
\text{保留信号}&e\\
\text{第一项}&\neg e\land AC(X)\\
\text{第二项}&\neg e\land\neg D(X)\land\neg D(Y)\\
\text{第三项}&\neg e\land AC(Y)
\end{array}
$$

例如正读时，后三行分别足以推出第 1、2、3 步读到 A。反读只会交换第一项和第三项。证明只用这些必要条件，并没有断言每张符合表格的记录都能在图上实现。见 [`Strip.Seen.legal`](Lean/ThirteenSignalClock.lean#L33)、[`Strip.Seen.frames`](Lean/ThirteenSignalClock.lean#L48)、[`Strip.Seen.separated`](Lean/ThirteenSignalClock.lean#L64)、[`Shuttle.triangle`](Lean/ThirteenSignalShuttle.lean#L92)。

## 三　给有向边一个整数

下表列出三个配对的左右判定。每行的词之间取“或”，一个词中并列的字母取“且”，叹号只否定紧跟的一个字母。撇号仅指配对的右式。例如首词 `gh!bxy` 表示 $g\land h\land\neg b\land x\land y$。

```text
α    gh!bxy !gp!hx !rqs!hx !p!s!byu !ph!xt
α′   !g!p!s!h !rs!hx g!r!p!qb g!rp!hu g!r!q!hy!t !gpht !g!p!q!s!by
β    gph!bxy g!pq!x !g!q!sxy!u r!p!x !qs!hx g!p!x!y !ph!xt
β′   !g!qbx !gs!h !gph!by!u !rqs!h !gpb!x !ph!yu g!pxt
γ    !rh!b!x!y!t g!rp!h!yu g!pxt g!r!p!qb !gqsh!bx
γ′   !pyt !gph!x!t !g!p!hx gp!qx g!r!h!yu rpxy !g!p!sx!u r!p!x !rp!s!hx!y
```

精确公式及配对见 [`Log.alpha`](Lean/ThirteenSignalMark.lean#L7)、[`Log.forward`](Lean/ThirteenSignalMark.lean#L59)、[`Log.mark`](Lean/ThirteenSignalMark.lean#L62)。定义

$$
\begin{aligned}
J(a,b)&=\bigvee_{k\in\{\alpha,\beta,\gamma\}}(k(a)\land k'(b^*)),\\
T(a,b)&=J(a,b)\lor J(b^*,a^*),\\
W(a,b)&=[T(a,b)]-[T(b,a)].
\end{aligned}
$$

只问能否命中，命中多次仍只算一次。核心在于**命中的边在同一三角形内只能延续一次**。若 $T(a,b)$，则 $T(a,c)$ 和 $T(c,b)$ 恰有一个成立，同时 $T(b,a),T(b,c),T(c,a)$ 都不成立。详见 [`Log.divide`](Lean/ThirteenSignalMark.lean#L64)、[`Log.pass`](Lean/ThirteenSignalFlat.lean#L23)。因此若存在一条命中的边，它的权重便被另一条边抵消。若没有命中则三项全零。两种情况都给出

$$
W(a,b)+W(b,c)+W(c,a)=0.
$$

这是整数等式。共享的边反读时严格变号，故内部抵消后外圈也必须为零。可是在五圈实际读到

| 席 | 角色 | 十一项 | 到下一席的 $W$ |
| --- | --- | --- | ---: |
| $p$ | A | `10110100000` | 1 |
| $q$ | B | `00110000000` | 0 |
| $r$ | A | `11111111111` | 0 |
| $s$ | C | `00000001100` | 1 |
| $t$ | D | `10000101100` | 0 |

两个正单位给出矛盾。若只保留奇偶，两个单位会一起消失。参见 [`Log.flat`](Lean/ThirteenSignalFlat.lean#L30)、[`Fifteen.Log.reverse_index`](Lean/ThirteenSignalWeight.lean#L43)、[`Shuttle.rim`](Lean/ThirteenSignalRim.lean#L70)、[`Shuttle.rim_weight`](Lean/ThirteenSignalWeight.lean#L51)。

## 四　计数与三块分支

在同边界、同支撑外取值的无重复完整实现表中，记总数为 $N$。前五次检查内已有出口的起点数为 $E$，前十次检查全受阻且回到原分组的起点数为 $H$。后者的集合记为 $U$。$F$ 在 $U$ 上单射，$U$ 和 $F(U)$ 都没有五步内出口，且按十五步禁形二者不交。于是

$$
2H+E\le N .
$$

若 $2H=N$，则一轮受阻的起点已经占满全表。每走一轮，“两轮后是否回到原分组”的答案就反转。以肯定答案起步，偶数列总是同一分组，任意相邻的两条奇数位记录分组不同。此处的“不同”只比较奇数列子序列中相邻两项。见 [`no_successor`](Lean/ThirteenSignalCount.lean#L57)、[`return_pack`](Lean/ThirteenSignalCount.lean#L61)、[`ten_bound`](Lean/ThirteenSignalCount.lean#L85)、[`ten_tight`](Lean/ThirteenSignalTight.lean#L42)、[`even_visit`](Lean/ThirteenSignalTight.lean#L66)。

再看**恰好三块且无双重复用**的反设。在 `Surface` 与 `TriangleSpan` 条件下，若控制位是 AD，[上一节的接根证明](ad-return.md)迫使控制位十步后保持原向。保持原向就又走向同一个小块，产生 $P,Q,P,Q$。这与本节矛盾，故 **AD 分支排除**。排除本身不要求邻点沿面连通。见 [`no_same`](Lean/ThirteenSignalApply.lean#L58)、[`impossible`](Lean/ThirteenSignalApply.lean#L66)、[`three_BC`](Lean/ThirteenSignalResult.lean#L87)。

剩下的控制位属于 BC。大块 $P$ 占一半，两小块 $Q,R$ 各占四分之一。恰在大块的行上十步全受阻且分组回返，即 $2H=N$。从一个小块起步，分组只能按

$$
Q,\quad P,\quad R,\quad P,\quad Q,\quad P,\quad R,\ \ldots
$$

轮换。每次抵达相同的字母只保证分组相同。见 [`next_Q`](Lean/ThirteenSignalResult.lean#L39)、[`next_R`](Lean/ThirteenSignalResult.lean#L46)、[`bouncing`](Lean/ThirteenSignalHalf.lean#L41)、[`half_ten`](Lean/ThirteenSignalHalf.lean#L60)。再假设邻点沿面连通，若三个候选块中所有参与支撑、每行十步后都翻向的外侧 BC 位各自接触面少于十四次，则已可推出双重复用。见 [`shortBC`](Lean/ThirteenSignalHalf.lean#L92)、[`bc_double`](Lean/ThirteenSignalHalf.lean#L100)。接触面数会计入带两个控制点的三角形，与最初的十二项对边表是两种计数。

## 五　证明怎样找到，怎样复核

发现权重时用过计算机。先以局部可行的时间记录探索边的整数线性约束，再把找到的符号关系压成三对布尔公式。正式证明没有读取搜索结果表，不调用整数求解器，也没有对平面图或不可避免构形分类。它确实包含有限命题分支。[`Log.alpha_divide`](Lean/ThirteenSignalAlpha.lean#L11)、[`Log.beta_divide`](Lean/ThirteenSignalBeta.lean#L11)、[`Log.gamma_divide`](Lean/ThirteenSignalGamma.lean#L11) 分别将两端的析取式展开为 $5\times7$、$7\times7$、$5\times9$ 个子目标，合计 129 个，再用 Lean 的命题推理处理各分支。三个顶点仍是任意变量。是否接受这种局部逻辑拆分，应和“完全不用计算寻找公式”分开判断。

由 [Study.lean](Lean/Study.lean) 导入。可在 `four-color/Lean` 目录运行 `python -B verify.py --replay`。这给出一项有条件的出口定理。**这里还没有排除三块的 BC 控制分支和更多分组，也未从一般平面性补齐本项目所用的全部几何条件。**
