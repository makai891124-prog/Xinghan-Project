# 从全区间的加权分拆数到每个 j ≥ 9 的候选集合

这条归约与短列估计独立。它对全部权重生效，代价是沿用一个外部渐近定理，且结论允许无穷稀疏的例外。本地的 [Ninth.lean](lean/Ninth.lean) 负责有限窗口包含、反射计数和冻结量词，下面写出另外需要的两个解析输入。

沿用 [复用主稿](r14reuse.md) 中的 $S,H=SN/\log^2N$，R 为全体有序真素数对数。定义 $D(N)=\#\{p:p,N-p\text{ 素},9p<N\}$。

**逐中心的边缘上限。** 对所有充分大偶 N，
$$
 D(N)\le (2/(9\cdot .499)+o(1))H < (23/50)H.
$$
在 $p<N/9$ 的素数序列中筛 $N-p$。令 $z=N^{.24}$，水平 $D_0=N^{.499}$。真素数补数超过 z。对整除 N 的素数不筛，其他素数的局部密度是 $1/(q-1)$，扩展模数都与 N 互素。一维上界线性筛和 Bombieri–Vinogradov 定理的接口见 [第九轮第 2 节](r9mixed.md)。这里端点改为 $N/9$，固定幂余量使 $D_0$ 在可用水平内，BV 对剩余类取最大值。筛前行数 $\sim N/(9\log N)$。局部乘积为 $(1+o(1))e^{-\gamma}S/(.24\log N)$，筛函数为 $2e^\gamma/(.499/.24)$。三者相乘即得。严格端点的单行差异可忽略。

**整段的外部输入。** 取任意固定 $\theta>1/3$，引用 [goldbach_unconditional_asymptotic_third](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/main/lean/Goldbach/Unconditional/Core.lean) 这一精确陈述作为输入。其结论给出某 $\delta>0$，对 $N\in[X,2X]$ 除去 $O_\theta(X^\theta)$ 个整数，
$$
  (\Lambda*\!_+\Lambda)(N)=N\sum_{q\le X^{1/3}}\mu(q)^2c_q(N)/\varphi(q)^2+O(X^{1-\delta}).
$$
卷积为正整数上的有序加法卷积，含素数幂。这里没有直接以常数下界版本替代奇异级数，也没有把无序对数乘错系数。

补足级数时对平方自由 q 逐素数取绝对值。$|c_p(N)|$ 在 $p\mid N$ 为 $p-1$，否则为 1，故
$$
 \sum_q q^{1/2}\mu(q)^2|c_q(N)|/\varphi(q)^2
 \ll\prod_{p\mid N}(1+\sqrt p/(p-1))\ll_\varepsilon N^\varepsilon .
$$
最后一步对充分大 p 将单项压到 $p^\varepsilon$。截尾为 $O_\varepsilon(X^{-1/6+\varepsilon})$，偶 N 的整乘积就是 S。去掉涉及二次及以上素数幂的行只损失 $O(\sqrt N\log^3 N)$，每个真素数对贡献至多 $\log^2 N$。因此这些好中心有 $R(N)\ge(1-o(1))H\ge(19/20)H$。

**与题面的连接。** 若 $4\mid N$，$N>j^3$，$j\ge9$，冻结证书迫使中央窗口没有素数对。每一有序素数对必落在 $9p<N$ 或 $9(N-p)<N$，反射给 $R(N)\le 2D(N)\le(23/25)H$，矛盾。事实上好中心在所有这些窗口中同时有至少 $(3/100)H$ 个有序真素数对。所以所有 $j\ge9$ 的大中心候选的**并集**在 $[X,2X]$ 内至多 $O_\theta(X^\theta)$，没有乘上 j 的数量。冻结命题若真，取 j=9 仍会要求这一个例外集有任意大的带局部 GRH 的四倍数。即便只剩对数多个例外，这个量词仍有可能。

**审计边界。** [外部声明表](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/main/STATEMENTS.md) 区分原工程与整理后仓库的复编进度。这里没有在 v4.36.0 重建那套工程。该引用含独立的 Dirichlet 零点定理依赖，绝不能用题面只对 N 的因子给出的局部 GRH 代换。在本地 Lean 的 unbounded 定理中，边缘上限明确作为前提，整段输入与解析渐近均未内置。
