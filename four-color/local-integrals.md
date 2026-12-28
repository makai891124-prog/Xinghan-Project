# 三个方向从哪里来，两次积分怎样拼回四个名字

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [撤去色名](frame-fields.md) · [三簇判据](field-clusters.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

给定同一张[五边界面表](real-reduction.md)。这里沿边或沿扇形逐步累加差值，所说的积分就是这种有限求和。没有假定一个连续曲面上的极限过程。

## 一　内点绕一圈，边界走一段

每张有向面 $(x,y,z)$ 在点 $x$ 的表中贡献有向对边 $y\to z$。把每条对边读成 $p(z)-p(y)$。首尾在内点全部抵消，外点 $x$ 剩下从五圈后继到前驱的差

$$
\sum_{(y,z)\text{ 在 }x\text{ 的表中}} (p(z)-p(y)) =
\begin{cases}
0 & x\text{ 在内部},\\
p(x^-)-p(x^+) & x\text{ 在五圈上}.
\end{cases}
$$

这一步由有向面表的边相消逐项推出，见 [`corner_sum`](Lean/FourteenFanFieldCorner.lean#L32)、[`inside_sum`](Lean/FourteenFanFieldCorner.lean#L49)、[`outside_sum`](Lean/FourteenFanFieldCorner.lean#L54)。还不能把“相消”直接读成“沿一圈能到达全部邻居”。两条分开的圈也会相消。

反向给定每条对边的任意整数 $W(y,z)$，沿面表允许的方向从一个邻点开始走，回到起点前累加。每个邻点至多一个来路，因此和唯一。把可达的点记成 1，其余记成 0。逐边读数不降，而总增量非正，故每条边两端可达性一致。面表的邻点连通条件现在才把结论传到所有邻点。见 [`single_at`](Lean/FourteenFanFieldTrace.lean#L27)、[`unique`](Lean/FourteenFanFieldTrace.lean#L47)、[`all_reached`](Lean/FourteenFanFieldReach.lean#L50)。

边界从后继出发，没有回到起点的边。内部则至多余下最后一条，所有未消的误差只可能落在它上面。由 [`potential_except`](Lean/FourteenFanFieldExcept.lean#L53) 和 [`criterion`](Lean/FourteenFanFieldResult.lean#L72)，对任意整数 $k$，

$$
\exists p\ \ \forall(y,z),\quad k\mid W(y,z)-(p(z)-p(y))
\quad\Longleftrightarrow\quad
\bigl(x\text{ 在内部}\ \Rightarrow\ k\mid\sum W\bigr).
$$

这里的全称量词只跑过这个点的对边表。当 $k=0$，整除读成整数上的严格相等。取 $k=3$、$W(y,z)=\sigma(x,y,z)$，给每个点独立取一个原点，就有局部标架 $U_x$，见 [`frames`](Lean/FourteenSignFieldRead.lean#L51)。

## 二　把不同观察者的零点对齐

先证明一条面表上的积分定理。沿边读数 $W$，反向读负值，每张面的三条边沿正向加起来为零，两项都按模 $k$ 理解。则存在顶点势 $p$，逐边有 $W(x,y)\equiv p(y)-p(x)$。见 [`on_disk`](Lean/FourteenGaugePeel.lean#L74)。

这里用到先前建立的[整数面表结构](integer-disc.md)。沿边界逐次剥去一张面与它的一条外露边，最后在树上取势。放回时，被去掉边的差已经由另两边和面等式决定。[`peel`](Lean/FourteenGaugePeel.lean#L49) 中的归纳按面表长度下降。逐面闭合是否足够，依赖这个盘的结构，有洞的任意表不在结论内。

现在令

$$
W(x,y)=U_x(y)-U_y(x).
$$

沿面求和恰为三个角上转向和的负值。三个角读到同一个符号，所以和被三整除。取势 $p$ 后，

$$
D(x,y)=U_x(y)+p(x)\equiv U_y(x)+p(y)=D(y,x)\pmod3.
$$

这里的 $D$ 取模三代表元。每一条边两端都认同它，每一张面的三个 $D$ 各不相同，原先的面转向逐一不变。见 [`mismatch_flat`](Lean/FourteenGaugeLocal.lean#L36)、[`synchronize`](Lean/FourteenGaugeLocal.lean#L55)、[`edge_separate`](Lean/FourteenGaugeBit.lean#L32)。

## 三　沿两条二值通道积分

把三个方向分别读成两个位置上的变化。方向 0 对应 $(0,1)$，方向 1 对应 $(1,0)$，方向 2 对应 $(1,1)$。每个方向至少改变一位。每个三角面的任一位恰好变化两次，见 [`channels`](Lean/FourteenGaugeBit.lean#L27)。

对两位分别用上面的积分定理，这次模数是 2。得到每个点的两位取值 $g(x)$，每条边至少一位有别，反算回来的方向正是 $D$。[`realize_edges`](Lean/FourteenGaugeResult.lean#L25)、[`to_color`](Lean/FourteenSignFieldRecord.lean#L53) 和 [`faithful`](Lean/FourteenSignFieldRecord.lean#L59) 保留了全部面符号。逆向从一个合法四色出发，按哪一位保持相同给边赋方向，每面恰有三个方向，绕内点读数相消，见 [`colors_local`](Lean/FourteenGaugeDirection.lean#L56)、[`from_color`](Lean/FourteenSignFieldRecord.lean#L49)。

三格与四个名字的关系由这一串兼容条件建立。单独写下两位符号能提供四个名字，仍然要证明每条边的非零变化和每个闭路的可积性。

## 四　边界是检验，并非追加约定

在五圈点 $x$，第一次求和留下 $D(x,x^-)-D(x,x^+)$。固定 $g(x)$ 后，其余三色到三个方向的对应一一可辨，所以 $q_x=0$ 等价于 $g(x^-)=g(x^+)$，见 [`dir_injective`](Lean/FourteenGaugeDirection.lean#L41)、[`outside`](Lean/FourteenSignFieldRim.lean#L38)、[`zero`](Lean/FourteenSignFieldRim.lean#L45)。

若相邻两点同时为零，五个邻点至多用三色，中心能取剩余色。反过来，若完整图有四色，五个邻点最多三色。先取一对相同的非相邻点，记边界为 $A,B,A,C,D$。此时 $C,D$ 异色，且都异于 $A$。$B$ 只能与 $C,D$ 之一相同，第二个零点就落在第一个零点的相邻位置。见 [`extra_repeat`](Lean/FourteenSignFieldResult.lean#L30)、[`from_full`](Lean/FourteenSignFieldResult.lean#L40)、[`exit_iff`](Lean/FourteenSignFieldResult.lean#L54)。

[上轮的归约](real-reduction.md)由项目的有限支撑、禁子式平面性出发。把上述局部结果接回该归约得到 [`four_iff_sign`](Lean/FourteenSignFieldResult.lean#L65)。内点平衡的存在已经由场景给出，两个相邻零点的共同存在仍待证明。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
