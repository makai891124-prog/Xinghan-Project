# 先消去顶点，再消去颜色

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [主文](kernel-field.md) · [换元说明](two-free-fields.md) · [核的互动页](kernel.html) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

取有限支撑表 $S$，不重复地列出所有用到的顶点。设 $|S|=n$。给无向边任选方向，每条只写一次，得表 $E$，$|E|=m$。[`present`](Lean/FourteenAdjacencySumEdges.lean#L70)、[`once`](Lean/FourteenAdjacencySumResult.lean#L29) 给出这样的一种写法。若给同一条边写两次，它有两个可选择的位置，计数会改变。下面的邻接矩阵解释始终用简单边表。

## 一　一组有符号的整数

对 $D\subseteq E$，记 $A_D$ 为只保留 $D$ 后的对称零对角邻接矩阵，行列都是**同一份** $S$，没有边的点也保留。矩阵内的计算在 $\mathbb F_2$ 上。$\mathbf1$ 是全一向量。定义

$$
Z=\sum_{D\subseteq E}(-1)^{|D|}[A_D\mathbf1=0]\ |\ker A_D|.
$$

括号表示条件成立取一，反之取零。矩阵外的加法、正负和基数都用普通整数。行和为零表示选中的每个顶点度数为偶数。[`expand`](Lean/FourteenKernelMatrixRows.lean#L74)、[`criterion`](Lean/FourteenKernelMatrixResult.lean#L38)、[`identify`](Lean/FourteenKernelMatrixResult.lean#L61) 核对了端点表和矩阵写法。

每份第一位 $p$ 有自己的带符号和

$$
S_p=\sum_{D\subseteq E}(-1)^{|D|}[A_D\mathbf1=0][A_Dp=0],
\qquad Z=\sum_p S_p .
$$

在同一个顶点上，通向 $p=1$ 的邻点数为偶数，总数也为偶数，便等价于通向两类的各自为偶数。这也是同一行的两种读法。若在每条边重新给端点取位，行和会失去这个意义。

## 二　正负号为什么这样定

在每条边 $xy$ 写下

$$
B_{xy}=1+p_x q_y+p_y q_x+t_x+t_y.
$$

这里 $p$ 固定，$q,t$ 是另两份二值场。把所有边上 $B$ 为偶数的条件合起来，记解数为 $L_p$。考虑同一笔有限和

$$
\sum_{q,t}\sum_{D\subseteq E}(-1)^{\sum_{xy\in D}B_{xy}} .
$$

先算内层，每条边的两个选取给出 $1+(-1)^{B_{xy}}$。全为偶数就得到 $2^m$，哪怕只有一条奇数边也得零。于是总和是 $2^m L_p$。见 [`orthogonal`](Lean/FourteenSignedSumEdges.lean#L45)。

反过来先固定 $D$。常数贡献 $(-1)^{|D|}$。任意 $t_x$ 的系数是选中的度数，任意 $q_x$ 的系数是选中的邻点第一位之和。若其中一个系数是奇数，翻这一位就成对抵消。全为偶数时，$q,t$ 的选择留下 $4^n$。见 [`vertices`](Lean/FourteenSignedSumRows.lean#L75)、[`fixed_edges`](Lean/FourteenSignedSumEliminate.lean#L54)。于是 [`dual`](Lean/FourteenSignedSumEliminate.lean#L73) 给出

$$
2^m L_p=4^nS_p.
$$

这解释了符号，也证明了 $S_p\ge0$。$L_p>0$ 恰好说 $p$ 可以补成合法四色，具体的可逆坐标在[下一篇](two-free-fields.md)。

## 三　一个比非负更强的二分

若有一组解，任取一批满足两条核条件的边。把该组解的各条偶数等式相加，全部顶点项都消成偶数，只剩边数必须为偶数。若没有解，$S_p=0$。空集贡献一，必有奇数边集与之抵消。结论是

| 第一位是否可补 | 保留的偶数边集个数 | 保留的奇数边集个数 |
|---|---:|---:|
| 可以 | 至少一 | 零 |
| 不可以 | 至少一 | 和偶数个数完全相等 |

见 [`length_even`](Lean/FourteenCancellationCharacter.lean#L67) 和 [`dichotomy`](Lean/FourteenCancellationResult.lean#L72)。因此对任意有限支撑图，$Z\ge0$，且 $Z>0$ 与可四色等价。见 [`zero_bound`](Lean/FourteenSignedSumResult.lean#L80)、[`graph`](Lean/FourteenAdjacencySumResult.lean#L60)。非平面图也满足这一等价。它本身给不出平面图所需的严格性。

[接着看两份读数为什么独立](two-free-fields.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
