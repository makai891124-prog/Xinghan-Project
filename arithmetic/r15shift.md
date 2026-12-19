# 从大谱估计到任意位移及测试序列

本稿用到 [goldbach-frontier](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier) 的**中间**引理。只引用其最后的加法系数定理不能直接得到下述结论。这里给出移植的纸笔证明，明确指出另用的全导子输入 $\mathcal G$。本地未复编该工程，引用状态依照 [原作者的说明](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/main/STATEMENTS.md)。

## 1　要用的两个推论

固定 $1/3<\theta<5/12$。X 取充分大的正整数，$L=\log X$。定义
$$
  g_Q(n)=\sum_{q\le Q}\frac{\mu(q)}{\varphi(q)} c_q(n),\qquad
  F_Q(n)=1_{[1,2X]}(n)\big(\Lambda(n)-g_Q(n)\big)
$$
（在支撑外直接取零）。$c_q$ 是 Ramanujan 和。取 $Q=\lfloor X^{1/3}\rfloor$ 或 $\lfloor X^{1/25}\rfloor$。有下述两条推论。

1. 存在 $\sigma>0$ 及对称集合 $\mathcal H_X\subseteq[-2X,2X]$，包括零，$|\mathcal H_X|\ll_\theta X^\theta$，使
$$
  h\notin\mathcal H_X \ \Longrightarrow\
   \left|\sum_n F_Q(n) F_Q(n+h)\right|\le X^{1-\sigma}.              \tag{S}
$$
2. 令 $u$ 为事先给定的任意有限支撑序列，$\sum|u|^2\le X^{1+o(1)}$。允许 u 依赖 X。在 $[X,2X]$ 内除 $O_\theta(X^\theta)$ 个整数外，
$$
 \left|\sum_n F_Q(N-n)u(n)\right|\le X^{1-\sigma'}
                                                                    \tag{U}
$$
其中 $\sigma'>0$ 只依赖 $\theta$。例外集可依赖 u。若测试序列可以逐中心任意重选，本结论不再适用。

全导子假设 $\mathcal G$ 指全部本原 Dirichlet 特征的 L 函数在开临界带内的零点实部均为 $1/2$。提升到非本原特征只增加或删去有限个 Euler 因子，这些因子在实部为正时不为零，因此同时覆盖外部工程的非本原特征表述。下文使用其标准推论，互素进度类下 von Mangoldt 和在 $[1,2X]$ 的任意子区间中等于区间长度除以 $\varphi(q)$ 加 $O(\sqrt X\log^{O(1)}X)$，模数至多 $X^2$。非互素类只可能有模数的素因子之幂，贡献 $O(L^2)$。参见 [Dirichlet 显式公式](https://kskedlaya.org/18.785/errorbounds.pdf#page=4)。题面局部 GRH 未覆盖这些模数。

## 2　先在外部工程的原尺度上证明 (S)

下述对应均按 [Defs.lean](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/main/lean/Goldbach/Defs.lean)、[PowerSavingDefs.lean](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/main/lean/Goldbach/PowerSavingDefs.lean)、[GeneralDefs.lean](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/main/lean/Goldbach/GeneralDefs.lean) 和 [GeneralCoefficient.lean](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/main/lean/Goldbach/GeneralCoefficient.lean) 所记。令 $p=\mathrm{exponentsFor}(\theta)$，则 $a(p)=\theta$。网格分母 $P=16X^2+1$，序列长度 $Y=2X$，$Q_0=\lfloor X^{1/3}\rfloor$，中心化函数是上述 $F_{Q_0}$。记 $\alpha_k=k/P$，$\widehat b(\alpha)=\sum_n b(n)e(n\alpha)$，$e(t)=\exp(2\pi it)$。令 $A\subset[X,2X]$ 为任意大小 $\lceil X^\theta\rceil$ 的集合，$\eta=X^{-\xi(p)}$。这正是 GTargets。使用如下上界
$$
 \frac1P \sum_{k=0}^{P-1}|\widehat F_{Q_0}(\alpha_k)|^2
      \left|\widehat{1_A}(\alpha_k)\right|
 < |A| X^{1-\xi(p)/4}.                                             \tag{R}
$$
**这里解释为何可使用绝对值。** 在 [GeneralShell.lean](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/main/lean/Goldbach/GeneralShell.lean) 中，spec_test_mass 从 CoeffGap 得到的 hLower 正是 (R) 的反面（两边再乘 P）。反设 (R) 不成立，从 hLower 往下，利用 $\|\widehat{1_A}\|_\infty\le |A|$ 和 Spec 以外模长小于 $\eta |A|$，得到
$$
 X^{1-\xi/4}\le
 \frac1P\sum_{k\in{\rm Spec}}|\widehat F_{Q_0}(\alpha_k)|^2+
 \frac{\eta}{P}\sum_k |\widehat F_{Q_0}(\alpha_k)|^2 .
$$
shell_mass 中 CoeffGap 只在生成 hTest 时用到，故由这个不等式原样得到 ShellBounds 和高分母壳上的质量至少 $X^{1-\xi/4}/4$。此后 GeneralCoefficient 的 rank_no_targets 只在调用 shell_mass 时使用 CoeffGap。其余输入分别是 [高壳与秩占用](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/main/lean/Goldbach/GeneralHighShell.lean) 的 high_shell、rank_occupancy，[分块](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/main/lean/Goldbach/GeneralRows.lean) 的 good_piece，以及 common_quotients。保留同一个 A、p 和壳。获得非空公共行集后，rank_length_bound 与 rank_gap 给出相同矛盾。未对任意相位系数使用该工程的无权集合结论。

对 $1\le h\le X$ 的位移集加 X，对 $X<h\le2X$ 的位移集保持不动，即可将每段移入目标区间。平移只改变 Fourier 相位。若任一段、任一符号有至少 $\lceil X^\theta\rceil$ 个自相关绝对值达到 $X^{1-\xi/4}$ 的位移，取其中恰好这么多个。因 $P>4X$，网格反演没有绕回，相关之和为
$$
 P^{-1}\sum_k|\widehat F_{Q_0}(\alpha_k)|^2\sum_{h}e(h\alpha_k).
$$
取绝对值与 (R) 矛盾。负位移由对称性处理。连同零在内总数至多 $1+8\lceil X^\theta\rceil$。这就证明了原尺度 (S)，适当缩小 $\sigma$ 即可。

## 3　把模型截短

写 $g_R(n)=\sum_{d\le R,\ d\mid n} w_d(R)$。由 $c_q(n)=\sum_{d\mid(q,n)} d\mu(q/d)$ 得
$$
 \sum_{d\le R}|w_d(R)|\le \sum_{q\le R}\frac{\sum_{d\mid q}d}{\varphi(q)}
             \ll R X^{o(1)},\quad
 |g_R(n)|\le\sum_{d\mid n}\frac{d}{\varphi(d)}
                     \sum_{k\le R/d}\frac1{\varphi(k)}\ll X^{o(1)}
$$
对 $1\le n\le2X$ 一致。对 $h\ne0,\ |h|\le 2X$ 令 $J=[1,2X]\cap[1-h,2X-h]$。记 $c(J)$ 为其中整数数目。用 $\mathcal G$ 的进度类估计，
$$
 \sum_{n\in J}\Lambda(n)g_R(n+h)
 =c(J)\sum_{q\le R}\mu(q)^2c_q(h)/\varphi(q)^2+
         O(X^{1/2+o(1)}R).
$$
逐个素数计算主项即可，一个 q 的局部均值为 $-c_q(h)/(q-1)$（此句 q 为素数）。交换两端亦同。两个模型的相关以 CRT 逐对计算，主项为相同截断级数乘 $c(J)$，截断点取两个上限的较小者。确实平均 $c_q(n)c_r(n+h)$ 由有限 Fourier 正交只在 $q=r$ 时非零，值为 $c_q(h)$，区间余项按整除展开至多 $O(R_1R_2 X^{o(1)})$。而
$$
 \sum_{q\ge1}\sqrt q\,\mu^2(q)|c_q(h)|/\varphi(q)^2
 \ll\prod_{p\mid h}(1+\sqrt p/(p-1))\ll X^{o(1)} .
$$
故把 $Q_0$ 改为 $\lfloor X^{1/25}\rfloor$ 至多改变相关 $O(X^{1-1/50+o(1)})$。零位移已列为例外。可缩小 $\sigma$ 使两种截断共用 (S)。

## 4　由 (S) 推出 (U)

记 B 为违例中心集，$b=|B|$。对每个中心选模为 1 的常数对齐符号，用 Cauchy，
$$
 b^2 X^{2-2\sigma'}
 \le \|u\|_2^2\left\|\sum_{N\in B} \epsilon_N F_Q(N-\cdot)\right\|_2^2
 \le X^{1+o(1)}
    \left(b |\mathcal H_X| X^{1+o(1)}+b^2 X^{1-\sigma}\right).
$$
取 $\sigma'$ 充分小，并在 (S) 先用 $(\theta+1/3)/2$，即得所需。只用对数幂个固定测试时亦可再向下微调 $\theta$，统一在一个例外集之外使用。

