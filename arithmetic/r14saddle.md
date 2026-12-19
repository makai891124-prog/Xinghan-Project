# 无典型性条件的有限维鞍点公式

本稿是 [r14sharp.md](r14sharp.md) 第 7 节的延伸，识别实际中心的过渡带代价。前四节不需要中心极限定理。所有结果均为独立待核查的纸笔推导，未在 Lean 中证明。

## 1　结论

沿用 [r14sharp 第 1 节](r14sharp.md) 的全部记号。特别地，$L=\log N,\ \kappa=1+\lambda_1,\ \alpha=\rho^{1/\kappa},\ u=L^\alpha,\ \ell=\log u$，$b_q=\log h(q)$，$T=\log\rho+\log P(L;N)$，$\mathcal E$ 为门槛 $\rho B$ 上的最小能量。固定 $0<\rho<1$、$0\le\lambda_j\le1,\lambda_0=1$。下文 $q$ 仅指不整除 N 的奇素数。设
$$
 g(s)=\sum_{q\le4u}\log(1+e^{s b_q}/q),\qquad
 \Gamma_N=\sup_{s\ge0}\{sT-g(s)\}.
$$
在 [r14reuse 第 3 节](r14reuse.md) 的全导子输入 $\mathcal G$ 下，对每个固定 $\varepsilon>0$，除 $[X,2X]$ 中 $O_{\rho,\varepsilon,\lambda}(X^{2/3+\varepsilon})$ 个偶中心外，
$$
 \boxed{\log(H/\mathcal E)=\Gamma_N+O_{\rho,\lambda}(\sqrt u).}       \tag{1}
$$
这里的 $\lambda$ 表示整列复用参数。对任何固定 k，此误差都是 $o(u/\ell^k)$。这给出一个依赖 N 的可计算公式，未断言其值可以统一地替换成只看 u 的函数。特别是 $T\le0$ 时 $\Gamma_N=-g(0)$，绝对值仅为 $O(\log\ell)$。

## 2　精度接口与能量上界

取 $\eta=L^{-1/2}$。照 [r14sharp 第 2 节](r14sharp.md) 将四类前缀估计精度提高至 $O(\eta)$。在 $[X,2X]$ 内使用公共 $(\log X)^{-1/2}$，N 和 m 以此相对宽度分箱，比固定精度多用至多对数幂个箱。外素数截断仍取固定光滑函数；内素数区间端点变化，素数定理允许任意固定对数次节省。大筛和 Parseval 中将坏点阈值缩小只增加 $O(\log X)$ 因子，对数权替换误差 $O(1/L)$。因此仍有固定 $s_0,\delta>0$，在同一例外集外，$D\le X^{s_0}$ 或 $|\log_X D-j/6|\le s_0$（$j=1,2,3$）时，倍长箱中坏互素前缀至多 $O(DX^{-\delta})$。后续所有构造可使用同一中心例外集。

为在 [r14reuse 式 (9)](r14reuse.md) 中取 $\gamma=\eta$，大乘子 a 的尾估计要改用较小的 Rankin 指数。统一地对 $d\le N$，
$$
 \sum_{a\mid d^\infty,\ a>X^\eta}1/a
 \le X^{-\eta/4}\prod_{q\mid d}(1-q^{-3/4})^{-1}
 \le \exp(-\eta\log X/4+O(L^{1/4})).
$$
末步将 $O(L)$ 枚因子按大小排列，第 j 枚至少 $j+1$。故尾部相对于单标签尺度的损失 $o(\eta)$，即使先损失 $L^2$ 也成立。依 [r14sharp 第 3 节](r14sharp.md)，用截断 Möbius 权时只须考虑 $\sqrt N<d\le C_\rho\sqrt N$；响应绝对值有界，异常 d 的总贡献 $O(HX^{-\delta/3})$。其余达标标签须满足 $\sum_{q\mid d} b_q\ge T-O(\eta)$。

令 $s(x)=x\log x/\kappa$。对 $0\le s\le s(5u/4)$，将 [r14sharp 式 (E)](r14sharp.md) 中的 t 取 s。在 $q\le4u$ 的积中将 $e^{sb_q}-1$ 增至 $e^{sb_q}$。由 $\kappa/q\le b_q\le\kappa/q+O(q^{-2})$，$q>4u$ 的对数尾部至多
$O(u^{5/16}\log L)=o(\sqrt u/\ell^2)$。又有 $s\eta\ll u\ell/\sqrt L=o(\sqrt u/\ell^2)$，因为 $\alpha<1$。乘上单标签上界 $O(HP(L;N)/\sqrt N)$，因 $\log P(L;N)=O(\log\ell)$，得到
$$
 \log(H/\mathcal E)\ge sT-g(s)-o(\sqrt u/\ell^2).                    \tag{2}
$$
异常 d 的贡献可吸收，因为 $s|T|\ll u\ell(1+\log\ell)=o(L)$。

## 3　如何选择 s，尤其是 T 偏小的情形

令 $t=s(x)$，$u^{1/4}\le x\le5u/4$，$a=\log x$。独立地以概率
$$
 p_q=(1+q e^{-tb_q})^{-1}\quad(q\le4u)
$$
选轴，令 P 为选中轴的无平方因子乘积，$W=\log J(P)$。直接展开可得
$$
 \Pr(P)=e^{tW-g(t)}/P,\qquad
 \mathbb E W=g'(t),\qquad
 V=\operatorname{Var}W=\sum_{q\le4u}b_q^2 p_q(1-p_q)
              \ll 1/(x a^2).                                      \tag{3}
$$
为核对方差，对 $q\le x/2$ 用 $1-p_q\le q/x^2$，贡献 $O((1+\log a)/x^2)$。对 $q>2x$ 用 $p_q\ll\sqrt x/q$，贡献 $O(x^{-3/2})$。其余按 $j\le(q/x-1)a<j+1$ 分箱，每箱由带对数次节省的素数定理至多有 $O(x/a^2)$ 枚，且 $p_q(1-p_q)\ll e^{-|j|/2}$，由 $tb_q-\log q=(x/q-1)a-\log(q/x)+O(a/x)$ 即得。求和给出 (3)，允许 N 缺失任意多枚素因子。

取大常数 K，使 $V\le K^2/(100xa^2)$。记 $\Delta(x)=K/(\sqrt x\,a)$。选 x 的规则如下。

* 若在左端 $x=u^{1/4}$ 已有 $g'(s(x))\ge T+2\Delta(x)$，就取左端。这覆盖 $T\le-2\Delta(u^{1/4})$，也允许小的正 T。
* 否则取 $g'(s(x))=T+2\Delta(x)$ 的解。在右端 $x=5u/4$ 时，对 $q\le9u/8$ 有 $1-p_q\ll u^{-1/9}$，这些 q 的 $b_q$ 总和至少为 $T+c/\ell$。后一估计由 [r14sharp 第 3 节](r14sharp.md) 将 $(9u/8,L]$ 内缺失素数补全得到，$c>0$ 固定。右端因此足够，连续性给出解，左侧不减且右侧严格递减。

这样 $g'(t)\ge T$，凸性保证 $\Gamma_N$ 可在 $[0,t]$ 上取得。由 (2) 得 (1) 的下侧。反方向用 Chebyshev，至少 $99/100$ 的概率满足 $|W-g'(t)|\le\Delta(x)$。对这些选择有
$$
       W\ge T+\Delta(x),\qquad t(W-T)\le O(\sqrt u).                \tag{4}
$$
内点情形用 $3t\Delta(x)=O(\sqrt x)$。在左端即使均值比 T 大很多，$|W|+|T|\ll 1+\log\ell$，故 $t(W-T)\ll u^{1/4}\ell(1+\log\ell)=o(\sqrt u/\ell^2)$。两种情形均有 $\eta+\ell/u=o(\Delta(x))$。

从上述事件中再选一个固定的轴数，鸽巢原理保证存在这样的 P 族 $\mathcal P$，总概率至少 $c/u$。因此按 (3)、(4)，
$$
 \sum_{P\in\mathcal P}\frac1P
 \ge \exp\{g(t)-tT-O(\sqrt u)\}.                                  \tag{5}
$$

## 4　共享面估计和返回真实行

对每个 $P\in\mathcal P$，有 $P\le\exp(5u)=X^{o(1)}$。按 [r14sharp 第 5 节](r14sharp.md) 用三枚可见大素数补齐至 $(1+\eta,1+2\eta)\sqrt N$，相对半宽取 $\eta/100$。三箱互不相交且各有 $\asymp(\eta/L)(\sqrt N/P)^{1/3}$ 枚合格素数。对小轴重复乘子截至 $\exp(5u)$，归一化对数期望 $O(\ell)$，故损失 $O(\ell/u)$。对每组 P，固定所选大轴的下标子集、小面及乘子后，每个坏前缀确定该子集的具体大轴选择，坏比例至多 $X^{-\delta+o(1)}$，其中箱宽所费 $\eta^{-3}$ 为对数幂。没有大轴时前缀为 $X^{o(1)}$，无坏值。面和乘子总数 $X^{o(1)}$，对每组 P 至少保留一半组合，无需再取中心例外集。

写 d 为补齐后的顶层乘积。每个非空面 $D\mid d$ 按主稿 (8) 有
$$
 m(D)\ge (1-O(\eta+\ell/u))\,\frac H3
             \frac{J(D)}D\,\frac{L}{\log(N/D)}.
$$
在顶层 $J(d)\ge e^W$，$d\le (1+2\eta)\sqrt N$，故由 (4) 通过门槛。这里须防止从 d 删轴时付出 $O(u/L)$ 的额外误差。每次从当前面 C 删去 q，右侧主量的比率为
$$
   \frac q{h(q)}\frac{\log(N/C)}{\log(N/C)+\log q}.
$$
当 $q\ge5$ 时首因子至少 $q-2\ge3$，第二因子至少 $1/2-o(1)$，故比率大于 1。$q=3$ 时至多损失 $1-O(1/L)$ 的乘性因子，且只出现一次。因此所有非空面均达标，且 $m(D)\gg H/D$。

按 [r14sharp 第 6 节](r14sharp.md) 的逐面加权 Cauchy 和逐箱次数界，
$$
 \mathcal E\gg H(\eta/L)^3\,
     \frac{\sum_{P\in\mathcal P}1/P}
     {\max_{P\in\mathcal P}\sum_{P'\in\mathcal P}
                          \sigma_1(\gcd(P,P'))/P'} .                \tag{6}
$$
其证明只要求三个大轴箱、统一的逐面下界和至少一半组合，无需小轴在同一带。设 $R=\pi(4u)\ll u/\ell,\ A=\sum_{q\le4u}1/q\ll 1+\log\ell$。记 $g_0=\gcd(P,P')$，有 $\sigma_1(g_0)/g_0\ll\ell$。从 P 到 $P'$ 若删去 k 枚就要添回 k 枚。删法至多 $R^k/k!$，所有添法的倒数权之和至多 $A^k/k!$。故 (6) 的分母至多
$$
  C\ell\sum_{k\ge0}(RA)^k/(k!)^2\le C\ell\exp(2\sqrt{RA}) .
$$
将 (5) 代入 (6)，即得 $\log(H/\mathcal E)\le tT-g(t)+O(\sqrt u)\le\Gamma_N+O(\sqrt u)$，完成 (1)。


## 5　独立待审的加强版

本节另用 [非同分布的 Berry–Esseen 不等式](https://arxiv.org/abs/2602.06234)。拟将式 (1) 的误差改为 $O(\sqrt u/\ell^2)$。先把第三节的 $\Delta(x)$ 改为 $1/(\sqrt x\,a^3)$，按同样规则重选 x。第 2 节、可解性、左端界与 $\eta+\ell/u=o(\Delta(x))$ 保持有效。仅需重做概率与重叠估计。

在 (3) 的原概率下要求 $q\le x/2$ 全部入选，$q>4x$ 全部不选。记此事件为 B。其概率至少为 $\exp(-O(1+x^{1/4}\log\ell))$。因为前一部分 $\sum(1-p_q)\le\sum_{q\le x/2}q/x^2\ll1$，每一项小于 $1/2$；后一部分 $p_q\ll x^{1/4}/q$。条件于 B，余下各枚仍独立，其均值改变量至多
$$
 \sum_{q\le x/2} b_q(1-p_q)+\sum_{q>4x}b_qp_q
        \ll 1/x+x^{-3/4}=o(\Delta(x)).
$$
记条件均值为 $\mu$、条件方差为 $V_1$。当 $V_1\le\Delta(x)^2/100$ 时，Chebyshev 给 $|W-\mu|\le \Delta(x)/2$ 的条件概率至少 $.96$。否则标准化后的三阶绝对中心矩之和至多
$$
 C/(x\sqrt{V_1})\ll a^3/\sqrt x ,
$$
因为每个随机加项去均值后绝对值至多 $C/x$。由 Berry–Esseen，所需条件概率至少为标准正态分布在 $[-\Delta(x)/(2\sqrt{V_1}),\Delta(x)/(2\sqrt{V_1})]$ 内的质量减去 $O(a^3/\sqrt x)$。由 $V_1\le V\ll1/(xa^2)$，故条件概率 $\gg a^{-2}$。两种情形都得到 $|W-g'(t)|\le\Delta(x)$ 的条件概率 $\gg a^{-2}$。

在 $x/2<q\le\min(4x,4u)$ 上，沿用 (3) 的分箱，记每箱可选总数为 $R_j\ll x/a^2$。当 $j\ge0$ 时把入选算作偏离，当 $j<0$ 时把未选算作偏离。记偏离数为 $D_j$。由 $tb_q-\log q$ 的同一公式，$\mathbb E D_j\le C R_j e^{-|j|/4}$。由独立性，
$\mathbb E e^{D_j}\le \exp((e-1)\mathbb E D_j)$，所以除至多 $O(a x^{-3})$ 的条件概率外，所有 $O(a)$ 个箱同时有
$$
       D_j\le C' R_j e^{-|j|/4}+3a .
$$
在同时满足两种限制的选择中，按各箱偏离数的整个向量取最大概率的一类 $\mathcal P$。至多有 $(1+4u)^{O(a)}$ 类，因而在原概率下该族概率至少 $\exp(-O(1+x^{1/4}\log\ell+\ell^2))$。其 $t(W-T)$ 上界也改进为 $O(\sqrt u/\ell^2)$，内点直接算 $3t\Delta(x)$，左端沿用原界。因此 (5) 的误差可改用 $O(\sqrt u/\ell^2)$。

最后逐箱比较 $P,P'$。各箱轴数相同，若该箱删去 k 枚并补回 k 枚，至少有一侧的选择范围只有 $D_j$ 枚，另一侧不超过 $R_j$ 枚，每枚新轴倒数至多 $2/x$。所以 (6) 的分母至多
$$
 C\ell\prod_j\sum_{k\ge0}\frac{(2D_jR_j/x)^k}{(k!)^2}
 \le C\ell\exp\left(2\sum_j\sqrt{2D_jR_j/x}\right).
$$
根式之和 $\ll\sum_j(\sqrt x\,e^{-|j|/8}/a^2+1/\sqrt a)\ll\sqrt x/a^2$。其余项均可由 (2) 和 (6) 吸收，得到所述加强版。该节不影响前四节的条件结论。

