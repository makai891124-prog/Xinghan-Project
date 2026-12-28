# 三角形把第二组自由度收回到全局一位

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [主文](kernel-field.md) · [上一节](two-free-fields.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

假定图的每条边都在三角形里。固定一份确能补全的 $p$ 和一个补全 $r$。看一个三角形 $xyz$。若 $p_x=p_y$，已有 $r_x\ne r_y$，第三点就不能再和它们同第一位。

这给出一条两步替换。沿异位边恒定的场 $w$ 满足

$$
w_x=w_z=w_y.
$$

于是在同位边上也恒定。由此可见，用异位边连接起来的各簇，正好是原图的各连通分量。见 [`third`](Lean/FourteenTriangleMassCross.lean#L34)、[`transfer`](Lean/FourteenTriangleMassCross.lean#L49) 和 [`factor`](Lean/FourteenTriangleMassCross.lean#L59)。

若图里的三角形沿共边连遍且非空，支撑表不多留孤立点，全图只能同时取零或同时取一。这里要检查表里的顶点。添一个孤立点，方程不变，计数会翻倍。详见 [`one_bit`](Lean/FourteenTriangleMassConnected.lean#L54)。

## 一　从存在到计数

设 $N_4$ 是四个名字有区别的合法着色数，允许用不满四个名字。在上述条件下，上一节的因子 $F_{\ne}(p)$ 对能补的第一位都等于二。不能补的那些，等式两边均为零。于是

$$
4^n S_p=2^{m+1}P_p,\qquad
4^n Z=2^{m+1}N_4 .
$$

这是 [`per_field`](Lean/FourteenTriangleMassResult.lean#L37)、[`exact_count`](Lean/FourteenTriangleMassResult.lean#L51) 和 [`triangle`](Lean/FourteenKernelMatrixResult.lean#L69) 给出的整数恒等式。方向、编号和任意分母都可以省去。同一张简单图的边表只要每边一次，长度和 $N_4$ 固定，所得 $Z$ 也就固定。

## 二　手算一个三角形

选中边以后，三个点都要求偶度。只有空集和全三角形留下。空集的核有八个向量。全三角形的每行要求另外两点相同，核里只有两个常向量，它的符号为负。所以 $Z=8-2=6$。代回得 $4^3\cdot6=2^4\cdot24$。三个有序顶点从四个名字中依次挑不同名字，确实是 $4\cdot3\cdot2=24$。

## 三　删掉中心以后

在原项目归约的场景里，删去五邻点中心，支撑表也删去这个点。原面表给每条剩余边一个三角形，沿面的传递仍然连通，其余顶点仍各有邻居。见 [`network`](Lean/FourteenFiveProbesDisk.lean#L47)、[`active`](Lean/FourteenFiveProbesDisk.lean#L63)。后面的 $n,m,Z$ 都在**删中心后的图**上取，直到明确换图为止。

[用两点筛选带符号系数](kernel-probes.md) · [五点手算图](kernel.html)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
