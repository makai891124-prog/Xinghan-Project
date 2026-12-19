# 局部特征和的平方根界本身挡不住整批缺失

这是 [r16red.md](r16red.md) 的反向试验。它只针对“用题面局部 GRH 得到逐个特征平方根界，然后忘掉素数来源”的证明路线。以下合成集合允许含合数，因而不能反驳真实素数的任何命题，也不满足预先指定的真实零点相位公式。

## 1　构造目标

固定充分大的偶 N，假设 N 的因子导子上的局部 GRH，写 $L=\log N$、$\ell=\log L$。固定非负非零光滑函数 $\Phi$，紧支撑在 $(1/3,2/3)$。在 $[N^{.15},N^{.31}]$ 内预先选取两两相隔至少因子 2 的尺度 $Q_1,\ldots,Q_J$，满足
$$
             1\le J\le C L\varphi(N)/N ,
$$
其中 C 固定。例如可以同时覆盖 [r16red 第 8 节](r16red.md) 的 x、y 两个尺度。若 $N/\varphi(N)$ 有界，可以取固定正比例的 $\log N$ 个尺度。

存在整数集合 $\mathcal B\subset(N/3,2N/3)$，每个元素都与 N 互素。它满足以下全部要求。

1. 没有 $b,b'\in\mathcal B$ 满足 $b+b'=N$，也没有 $b\in\mathcal B$ 使 $N-b$ 为真素数。
2. 对所有所选尺度、每枚 $Q_j\le q\le1.01Q_j$ 的素数以及任意素数 v，没有 $b\in\mathcal B$ 使 $N-b=qv$。因此若把原题外面的真素数替换成这个集合，同时保留内层的真实素数，则前一稿的单轴配对可以整箱为零。
3. $\#\mathcal B\asymp N/L$。令
$$
 T_\chi=\sum_{b\in\mathcal B}(\log b)\Phi(b/N)\chi(b).
$$
则对模 N 主特征与所有非主特征一致有
$$
        T_0=N\int\Phi+O(\sqrt N\,L),\qquad
        \max_{\chi\ne0}|T_\chi|\ll \sqrt N\,L .
$$
并有 $\sum_{\chi\bmod N}|T_\chi|^2\sim\varphi(N)NL\int\Phi^2$。这同时匹配光滑主项、单特征上界的量级和 Parseval 总量。

## 2　删除反射方向的真素数与指定半素数

令 $I=(N/3,2N/3)$。取固定光滑 $0\le h\le1$，支撑在 $(.99,1.02)$，在 $[1,1.01]$ 上等于 1。对 $n\in I$ 置
$$
   M(n)=1_{n\ {\rm prime}}+
      \sum_{j=1}^J\sum_{\substack{qv=n\\q,v\ {\rm prime}}} h(q/Q_j).
$$
因在覆盖范围内 $q\ll N^{.31}$ 而 $v\gg N^{.69}$，较小因子唯一；又因各箱不交，有 $0\le M\le1$。由素数计数上界，
$$
         \sum_{n\in I} M(n)\ll N/L+J N/L^2\ll N/L .
$$
与 N 互素的整数在 I 内有 $\varphi(N)/3+O(\tau(N))$ 个，对于任一固定光滑权同样可按约数容斥得到相应积分近似。因 $\varphi(N)\gg N/\ell$，令
$$
 c_N=\frac{N\int\Phi}{\sum_{m\in I,\ (m,N)=1}\Phi(m/N)(1-M(N-m))},
$$
则 $c_N=(1+o(1))N/\varphi(N)$。

对非主特征有
$$
 \left|\sum_{m\in I}\Phi(m/N)\chi(m)(1-M(N-m))\right|
          \ll \sqrt N(1+J).                                        \tag{1}
$$
无 M 的项由模 N 的离散 Fourier 反演得到。若 $\chi$ 从导子 f 提升，先按额外素因子作容斥，对每个约数 a 的和由本原 Gauss 和及 Poisson 求和得
$$
 \left|\sum_s\Phi(as/N)\chi^*(s)\right|
 \ll \frac{N}{a\sqrt f}
       \sum_{k\ne0}(1+|k|N/(af))^{-2}
 \ll \sqrt f\,af/N .
$$
这里 $a\mid N/f$，主频为零。求和后至多
$\sqrt f\sum_{a\mid N/f}af/N\le \sqrt f\,\tau(N/f)\le 2\sqrt N$。

变元换成 $n=N-m$ 后，M 中真素数项用局部 GRH 的光滑素数和界 $O(\sqrt N)$，因为不含对数权。对每个半素数箱用
$$
   \sum_{q,v\ {\rm prime}}\chi(q)\chi(v)h(q/Q_j)\Phi(1-qv/N)
               \ll\sqrt N .                                       \tag{2}
$$
具体地，先加一固定光滑截断于 $v/(N/Q_j)$，在所需支撑上等于 1。在 $\log(qv/N)$ 变量对最后的 $\Phi$ 作 Fourier 反演，分离 q 与 v。对固定尺度 $R\in[N^{.14},N^{.86}]$ 上的无对数权光滑素数和，
$$
 \sum_{p\ {\rm prime}}\chi(p)w(p/R)(p/R)^{it}
              \ll \sqrt R\,(1+\log(2+|t|)).
$$
理由是对 [光滑显式公式](https://kskedlaya.org/18.785/errorbounds.pdf#page=4) 取 $w(u)L/\log(Ru)$，其任一固定阶导数一致有界。非平凡零点和由单位高度零点数及权的快速衰减，至多 $O(\sqrt R\log(N(2+|t|)))$。对素数幂用 $\sum_{p^j\le CR,\ j\ge2}\log p\ll\sqrt R\log R$，提升特征损失 $O(L)$，最后整体除以 L。于是两个无对数权的界相乘，再用反演核快速衰减，得到 (2)。这就证明 (1)。

## 3　保留实际集合的零一性与方向

对每个互素的 $m\in I$ 赋予入选概率
$$
          p_m=c_N(1-M(N-m))/\log m .
$$
对每对 $\{m,N-m\}$ 独立作一次三选一的试验，分别以概率 $p_m$、$p_{N-m}$、$1-p_m-p_{N-m}$ 选择 m、选择 $N-m$、两个都不选。这里“独立”只要求不同的无序对之间独立，因 $\max p_m\ll\ell/L$，第三种概率非负。$N/2$ 不互素，不需处理单点。构造立即给出前两条完全缺失。

由 (1) 和 J 的上界，非主特征的 $\mathbb E T_\chi$ 至多 $O(\sqrt N L)$，主特征期望恰好是 $N\int\Phi$。每个无序对的贡献模长 $O(L)$，全部方差之和 $O(NL)$，因为 $\sum_m p_m\asymp N/L$。对实、虚部各用独立有界变量的 Bernstein 不等式，在门槛 $C'\sqrt N L$ 处取足够大的固定 $C'$，单个超界概率小于 $N^{-3}$。对全部特征取并集，损失 $o(1)$。集合大小也以概率 $1-o(1)$ 为 $(1+o(1))\sum p_m$，由方差界得到。最后，
$$
 \mathbb E\sum_{b\in\mathcal B}(\log b)^2\Phi(b/N)^2
            =(1+o(1))NL\int\Phi^2 .
$$
由同一容斥计数、$M$ 的总量和 $c_N$ 即得，方差至多 $O(NL^3)$。因此以概率趋于一该量具有同样的渐近式。用特征正交即得第三条。

这说明即使同时观察许多尺度，主项和全部非主特征的一致大小仍可与整批单轴缺失共存。具体中心的素数支撑、特征之间的相位关系或同等强度的算术信息仍需额外使用。


进一步把 $\Phi$ 的支撑收窄到 $(.496,.56)$ 且在 $[.50,.55]$ 上恒为 1，[前稿](r16red.md) 的反向特征和恒等式 (2) 也可同时保留。因为那五类补数的支撑均在 $n/N\le .4941$，故其在模 N 上与 $\Phi$ 的支撑不交。取前稿第 8 节两尺度时，两个单轴的缺失概率均为 1。这里并未仿造整体素数集在不同支撑上的共同分布，亦未强迫其余三类缺失。
