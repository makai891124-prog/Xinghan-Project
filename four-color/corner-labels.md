# 三角形的角怎样传递读数

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [公共边](shared-edge.md) · [盘上的积分](local-integrals.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

固定一张归约盘和一批偶度边 $D$。对每个顶点的每份标价，只能在全图指定一次。以下所有计算均用同一批 $D$。模二加法写 $\oplus$，普通加减保留整数含义。

## 一　先把一个人的读数带过面

令 $p\in K_D$。在入选边上写 $p(x)\oplus p(y)$，别处写零。每个顶点周围加起来为零，因为顶点自己的贡献乘了偶数次，邻居的贡献由核条件消去。

盘上存在一份面读数 $P$，外部取零，跨过一条边时两侧的差模二正好是上述记录。这个步骤使用了盘的结构。Lean 先证明这份边记录与一切顶点差的配对为偶，再用盘上三角形的积分把一切局部闭合的试探量还原成顶点差，最后消去面上的线性方程，得到 $P$。见 [`orthogonal`](Lean/FourteenDiskDualResult.lean#L44)、[`flat_bit`](Lean/FourteenDiskDualResult.lean#L58)、[`whole`](Lean/FourteenDiskDualWhole.lean#L63)、[`potential`](Lean/FourteenDiskDualResult.lean#L67)。

现在在面 $F$ 的角 $x$ 写 $p(x)\oplus P(F)$，把所有人的答案并成标签。沿有向边 $xy$ 读它这一侧的起点、终点标签 $a,b$。对面沿 $yx$ 读，结果如下。

| 过边方式 | 本侧按 $xy$ 读 | 对侧按 $yx$ 读 | 沿用哪个角 |
|---|---|---|---|
| 未选边 | $a,b$ | $b,a$ | 同一顶点 |
| 入选边 | $a,b$ | $a,b$ | 另一端 |

见 [`simultaneous`](Lean/FourteenKernelThreadsTurns.lean#L53)、[`crossing`](Lean/FourteenKernelThreadsTurns.lean#L76)、[`continuing`](Lean/FourteenKernelThreadsTurns.lean#L82)。一个面的两个角同时加了同一份量，异或后正好消掉，所以 $a\oplus b=d(xy)$，见 [`compare`](Lean/FourteenKernelThreadsPattern.lean#L64)。

## 二　先守住整数，再降到奇偶

给每种标签任意整数读数 $g$。写 $W_g(xy)=g(a)-g(b)$。沿一个面走一周，三个差正好相消。在入选边上，换侧、倒向以后 $W_g$ 不变。给顶点另写任意整数 $t_x$，有

$$
\sum_{xy\in D} W_g(xy)(t_x+t_y)=0.
$$

可以这样亲手验证。每个角的标签先扣掉该顶点在外部基准下的读数，再乘 $t_x$。沿面把每条边起点的结果减终点的结果求和，所有角都原地相消。换成按边求和，外部一侧本来就是零，未选边相消，入选边恰好留下上式的一项。也正因为要扣掉基准，盘的外边界不会凭空贡献一项。见 [`local_sum`](Lean/FourteenCornerSumWeave.lean#L59)、[`price`](Lean/FourteenCornerSumWeave.lean#L65)、[`no_price`](Lean/FourteenCornerSumWeave.lean#L75)、[`conserved`](Lean/FourteenCornerSumIntegral.lean#L56)。

换一把尺 $h$。虽然 $W_h$ 在某些边上反向也不变，模二以后却满足反对称和每面闭合。它在这张盘上可以写成顶点差。把相应的顶点读数当作上式的 $t$，得到

$$
\sum_{xy\in D} W_g(xy)W_h(xy)\equiv 0\pmod 2 .
$$

见 [`orthogonal`](Lean/FourteenCornerSumResult.lean#L45)。这里只有第一个等式保证整数为零，第二个等式只保证偶数。

## 三　从两盏灯读到整行

只在一种标签 $A$ 上令 $g=1$，其余为零。只在另一种标签 $B$ 上令 $h=1$。两差相乘，正遇到无序对 $\{A,B\}$ 时给负一，其余给零。所以每对不同标签在入选边上出现偶数次，见 [`two_lamps`](Lean/FourteenCornerSumResult.lean#L62)、[`pairs`](Lean/FourteenCornerSumResult.lean#L67)。

把异或结果相同的无序对并在一起，任何非零结果仍出现偶数次。Lean 的 [`even`](Lean/FourteenPairedEdgesResult.lean#L79) 只对实际出现的有限边表归纳，无须给所有可能的标签编号。取所有核向量为坐标就得到[公共边定理](shared-edge.md)。

[每簇究竟贡献多少](angle-count.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
