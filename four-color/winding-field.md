# 沿五个位置读一圈，能否听见一个整数？

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [标价场主文](frame-fields.md) · [三份记录](triple-fields.md) · [下一步](blank-faces.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

五个人各自交出一个余数。读数为零，表示左右的两个人复用了同色。过去我们要寻找相邻两零。这一次试着只留一个总数。**先在一份静态实现里完成一圈，再谈不同实现之间的变化。**

## 一　把余数读成最短的一步

沿用[五轮场景和符号](local-integrals.md)。每张面都取 $\pm1$，所有内点的和都是三的倍数。五圈读数 $Q_i$ 是相邻两条圈边的方向差，取前一条减去后一条，模三。让

$$
m(a)=((a+1)\bmod 3)-1,\qquad w(Q)=\frac13\sum_{i=0}^4 m(Q_i).
$$

余数 $0,1,2$ 各走 $0,+1,-1$ 步。沿圈相加，原始的方向差一项项抵消。每次换成最短一步只会改变三的整数倍。因此 $w$ 是整数，见 [`integral`](Lean/FourteenWindingInteger.lean#L57)。Lean 中定义用整数除法，这一步保证没有余量。

五席合法着色至少有一次复用。若隔两席出现两个零，绕到另一侧就会迫使相邻两点同色，所以这样的两个零不能共存。见 [`run`](Lean/FourteenWindingParity.lean#L39)。

* 恰有一个零。余下四步为 $\pm1$，和是绝对值不超过四的偶数，又要被三整除，只能是零。
* 有相邻两零。余下三步为 $\pm1$，和是绝对值不超过三的奇数，又要被三整除，只能是 $\pm3$。

于是对每一份合格符号场，有

$$
\text{出现相邻两零}\quad\Longleftrightarrow\quad w\ne0
\quad\Longleftrightarrow\quad |w|=1 .
$$

见 [`five.even`](Lean/FourteenWindingParity.lean#L64)、[`five.odd`](Lean/FourteenWindingParity.lean#L76)、[`value`](Lean/FourteenWindingResult.lean#L33)。例如 $(-1,-1,-1,0,0)$ 走完一圈，$(1,0,-1,1,-1)$ 走回原处且净量为零。只看模三总和，两者恰好无法区分。

**整体命题**　项目的一般四色命题等价于每个同表场景都存在一份内部平衡、全表非空且 $w\ne0$ 的场。见 [`witness`](Lean/FourteenWindingResult.lean#L46) 和 [`four_iff_winding`](Lean/FourteenWindingResult.lean#L53)。十步回返中追踪的是同一顶点随时间的变化。这里追踪的是固定时刻沿外圈的三个方向，约定与取值范围都不同。

## 二　为什么恰好出现三次幂

只知道余数，能直接计算这个整数的模三值吗？若 $a=m(a)+3t$，展开立方得

$$
a^3\equiv m(a)^3=m(a)\pmod 9 .
$$

一次幂的差只保证含一个三。立方展开的线性项还带一个三，恰好使读数从模三提升到模九。见 [`cube_mid`](Lean/FourteenCubicCube.lean#L41) 和 [`lift_winding`](Lean/FourteenCubicLift.lean#L63)。

对任意 $\sum_i Q_i\equiv0\pmod3$ 的五元组，记 $e_j$ 为第 $j$ 个初等对称式。恒等式

$$
\sum_i Q_i^3=e_1^3-3e_1e_2+3e_3
$$

右边前两项都被九整除，于是可以在整数中约去三，得到

$$
w(Q)\equiv e_3(Q)=\sum_{i<j<k}Q_i Q_j Q_k\pmod3 .
$$

见 [`newton`](Lean/FourteenCubicPower.lean#L41)、[`closed_power`](Lean/FourteenCubicPower.lean#L46)。在真实的完整场上，十个三重乘积之和模三非零，恰与出口等价，见 [`cubic_exit`](Lean/FourteenCubicPower.lean#L58)。这个表达里连位置的先后都看不见了。次序仍由输入负责，保证了五元组的可实现性，以及两个零只能相邻。

## 三　三次容斥留下什么

写 $\Delta_R F(Q)=F(Q+R)-F(Q)$。对 $Q,R,S,T$ 各自模三闭合的情形，

$$
\Delta_R\Delta_S\Delta_T w(Q)\equiv
2\sum_i R_i S_i T_i\pmod3 .
$$

这是 [`polar`](Lean/FourteenCubicPolar.lean#L52)。把八个角的立方项按容斥相减，缺少任一增量的项都消失，整数上剩下六倍的逐席三重乘积。再用模九的提升，才得到上面的二。基点消失，三份改变的共同作用留下来。

**要分清两种三重相遇。** [上一节](triple-fields.md)在一个真实内点周围逐面相乘，再问每个内点是否平衡。这一节在外圈逐席相乘。只有当八个角都能由同一张表上的合法实现给出时，右边非零才能推出八角中至少一个是出口。余数向量当然可以相加，但两份合法的正负号相加会产生零。我们接着[保留这些零](blank-faces.md)，看看它们具体出现在什么地方。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
