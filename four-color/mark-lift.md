# 事先说好哪些边有标记，能不能原样还给我

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [两份一位报告](two-readings.md) · [校准后唯一](four-names.md) · [奇度流](odd-flow.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

给内边各选一个方向记在 $D$ 中，标记 $T_e$ 取零或一。Lean 接受任意整数，仅看它的奇偶。无标记是偶，有标记是奇。取项目[五轮归约](real-reduction.md)所用的面表，其中内边两个方向各出现一次，圈边出现一次。下文到第四节为止只用 [`sheet`](Lean/FourteenStripFlowSheet.lean#L26) 中的条件。

## 一　只给标记，什么时候能填面号

给每张面一个模二读数 $P$。要求标记边两面同值，未标记边两面异值。写 $P_{xy}$ 为沿 $xy$ 读到的那张面的值，三个边位共用同一个值。所求方程为

$$
P_{xy}-P_{yx}\equiv 1-T_{xy}\pmod 2 .
$$

**充要条件**是任取不碰五圈的点集 $H$，穿出它的标记边数与 $H$ 中各点在面表上的角数之和同奇偶。见 [`exact`](Lean/FourteenParityMarksResult.lean#L110)。角数在内点等于删点图的度数，[此前的计数证明](binary-field.md)已给出。对单点逐一相加，内边两端同时入选时被计两遍，因此也可按单点理解。

必要性可以绕每个内点走一周。异值次数必偶。Lean 同时处理一批内点，给点记 $h_x=[x\in H]$，每面绕一周的 $h_x-h_y$ 之和为零，乘以同一面值再加起来，见 [`cancel`](Lean/FourteenParityMarksResult.lean#L61)、[`recovers`](Lean/FourteenParityMarksResult.lean#L92)。

## 二　充分性中真正要补的缺口

给每条有向边一个整数 $W$，反向变号，五圈取零。称它为探针。若它的每面和都是偶数，[圆盘积分](local-integrals.md)给出点上的模二原函数。五圈原函数为常数，减去这个常数，探针就只剩某个内点集的割。见 [`cut_probe`](Lean/FourteenParityMarksProbe.lean#L61)。

于是第一节的条件等价于，对每一份这样的平坦探针都有

$$
L(W)=\sum_{xy\in D}(1-T_{xy})W_{xy}\equiv0\pmod 2 .
$$

见 [`orthogonal`](Lean/FourteenParityMarksCross.lean#L84)。接下来需要把“在所有平坦输入上消失”变成“可以由逐面读数相加表示”。下面给出直接的消去证明。

记 $R_f(W)$ 为一张面的和。假定 $L$ 在一批面和都为偶数的探针上消失。暂时拿掉一张面 $f$。

- 若仍消失，就不需要这一行。
- 若不再消失，取一份见证 $U$，它在其余各行都为偶，$L(U)$ 为奇。因此 $R_f(U)$ 必奇。现取任意在其余各行都为偶的 $W$。当 $R_f(W)$ 为偶，原假设给 $L(W)$ 偶。当它为奇，$W+U$ 通过所有行，故 $L(W)$ 为奇。两种情形都得到 $L(W)-R_f(W)$ 偶。

第二种情形就减去这一行，继续处理其余面。见 [`erase`](Lean/FourteenFormsErase.lean#L94)、[`extend`](Lean/FourteenFormsExtend.lean#L81)。最后得到一份逐面系数，表示 $L(W)\equiv\sum_f P_fR_f(W)$。用只在一条内边上取正一、反向取负一的探针读取系数，就得到第一节的方程，见 [`dual`](Lean/FourteenFormsResult.lean#L97)。

在完整归约场景中，两份解之差跨内边不变。沿相邻三角面传播，所有面都差同一位。因此任选一面校准后唯一，见 [`rigid`](Lean/FourteenSingleFrameResult.lean#L60)、[`normalize`](Lean/FourteenSingleFrameResult.lean#L90)。这里唯一的是模二读数。

## 三　把第一位放回来

再给每点一位 $\mu$。要求每面有两值，每条标记边两端同值。取第一节的解，把面值零、一分别读成符号 $\sigma=+1,-1$。在面上依次写

$$
U_{xy}=\begin{cases}
0 & \mu_x=\mu_y,\\
\sigma_{xy} & \mu_x\ne\mu_y .
\end{cases}
$$

同位边两面都写零。异位边不能有标记，两面必相反，读数也反号。每面恰有两条异位边，因此面和是 $2\sigma$。见 [`agree`](Lean/FourteenPrescribePut.lean#L76)、[`net`](Lean/FourteenPrescribePut.lean#L97)、[`legal`](Lean/FourteenPrescribePut.lean#L110)。

再把这份三值表[积分到模四](face-cuts.md)。在每个顶点，若所获余数的奇偶与 $\mu$ 不同，就给它加一。沿真实边，这两个端点总是一起加或一起不加，故每个增量保持原样。这样连第一位都逐点对齐，见 [`restore`](Lean/FourteenPrescribeRestore.lean#L79)。两侧同号恰好就是[奇度流非零](switch-signs.md)，因此这份着色精确兑现了每一处标记，见 [`produce`](Lean/FourteenPrescribeProduce.lean#L90)。

## 四　量词为什么重要

[先前的存在判据](odd-flow.md)已经足以判断一个第一位场能否补全。当时从一份标记出发，证明某份补全存在，并没有保证从那份补全重新读出的标记就是原来的这一份。这次把标记也当作要一并实现的输入，[`required`](Lean/FourteenPrescribeResult.lean#L69) 和 [`exact`](Lean/FourteenPrescribeResult.lean#L84) 证明了双向等价。

整个过程仍允许在不改变这两份报告时重新给色名编号。下一篇精确数这部分信息。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
