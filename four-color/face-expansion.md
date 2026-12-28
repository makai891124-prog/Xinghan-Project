# 一张面只问三处能不能分开

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [核与符号和](signed-kernel.md) · [切换一张面](triangle-toggle.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

还是两位 $p,q$ 共同给一个点命名。给三角面 $F=xyz$ 一个符号

$$
\chi_F(p,q)=(-1)^{p_x(q_y+q_z)+p_y(q_z+q_x)+p_z(q_x+q_y)}.
$$

若 $p$ 在三处相同，指数为偶数。否则设 $p_x=p_y\ne p_z$，指数同余于 $q_x+q_y$。恰在三处合起来用了三个不同的名字时，这个符号为负一。见 [`equal_first`](Lean/FourteenFacePairTriangle.lean#L65)、[`three`](Lean/FourteenFacePairTriangle.lean#L75)。

## 一　两个求和次序

全图合法时，每一张面都给 $1-\chi_F=2$。只要有一张面不合法，乘积就为零。令 $\mathcal F$ 为整张面表，$m=|\mathcal F|$，$n$ 为删中心后的顶点数。先对所有 $p,q$ 求和就得到 $2^m N_4$，其中 $N_4$ 数删去中心以后的合法着色。

换次序，先把乘积展开。每个被选的面贡献一次负号，组成子表 $T$。各条边若在两面中出现两次，在指数中就抵消。将出现奇数次的边记作 $D(T)$。每点的度数为偶数。

固定 $T,p$，再对所有 $q$ 求和。只要 $p$ 有一行违反 $D(T)$ 的核条件，翻动那一处的 $q$ 就把正负配掉。反之所有符号相同，留下 $2^n$。写 $k(T)=|K_{D(T)}|$，于是

$$
P=\sum_{T\subseteq\mathcal F}(-1)^{|T|}k(T),\qquad
2^m N_4=2^n P.
$$

见 [`faces`](Lean/FourteenFaceExpansionFaces.lean#L57)、[`fixed`](Lean/FourteenFaceExpansionFaces.lean#L73)、[`identity`](Lean/FourteenFaceExpansionResult.lean#L59)、[`exact`](Lean/FourteenFaceExpansionResult.lean#L82)。选面按位置计数。Lean 的核运算可直接带重边，[`conserved`](Lean/FourteenBoundaryParityRows.lean#L51) 说明在这里可以消去成对的边。

## 二　平面上额外多出来的选择

$|T|$ 与 $|D(T)|$ 同奇偶，因为每张面贡献三条边，每次抵消减二。负项必有一条[全核都无法分开的边](shared-edge.md)。它至少出现在一张被选面上。删去这样一张面，恰好切换三条边，而这次变化后核的大小一定不减。见 [`parity`](Lean/FourteenBoundaryParityFilter.lean#L76)、[`side`](Lean/FourteenBoundaryParityResult.lean#L45)、[`delete_one`](Lean/FourteenBoundaryParityResult.lean#L79)。

从式子看，颜色情报已经被拿走。我们在问一批顶点上的同一性，经过一张面的切换可以保留多少。答案有[精确的四倍关系](triangle-toggle.md)。最后要放回中心还要加上[边界条件](boundary-weight.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
