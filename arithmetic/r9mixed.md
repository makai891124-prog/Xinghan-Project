# 四分之一次方以外的粗糙行与非对称检验

## 1　结论和量词

沿用 r8mixed.md。对充分大的偶数 $N$，令 $L=\log N$，$W=N/\varphi(N)$，$H=WN/L^2$。素数 $p$ 取自 $(N/3,2N/3]$，$n_p=N-p$，$\mathcal A=\{n_p\}$，$P=|\mathcal A|\sim N/(3L)$。标签 $A_p$ 含 $n_p$ 中所有立方不超过 $N$ 的素因子。合法模数 $d$ 均平方自由、$d\le\sqrt N$、素因子均不超过 $N^{1/3}$，且取 $(d,N)=1$。最后的互素条件没有损失，因为若 $d\mid n_p$，则 $(d,N)\mid p$，而 $d<p$。令
\[
 F_p=\sum_{d\mid n_p}w_d,\quad w_1=1,\qquad
 E=\sum_{A_p\ne\varnothing}F_p^2.
\]
所有系数均可为实数，未使用局部 GRH，也未假设窗口没有真素数配对。

**定理。** 存在绝对常数 $\Delta\in(0,.00001]$ 和 $c>0$，置 $b=1/4+\Delta$。

1. 对每个充分大的偶数 $N$，至少 $cH$ 个中央行的 $n_p$ 没有不超过 $N^b$ 的素因子。这里允许空标签。
2. 对每个固定 $A>0$，若支撑在 $d\le N^b$ 且 $\sum_d |w_d|^2/d\le L^A$，则每个充分大的偶数上都有 $E\ge cH$，起点可依赖 $A$。特别是全部系数只有固定次对数增长时成立。**不附加任何两个支撑模数的最小公倍数形状条件。**
3. 对任意合法权重、每个固定 $A>0$，在充分大 $N$ 上若 $E<2$，则
\[
 \sum_{\substack{d\le N^b\\ |w_d|>L^A}}\frac1d
 +
 \sum_{\substack{d>N^b\\ |w_d|>L^{-10}}}\frac1d
 \ \ge\ L^{-(4A+22)}.
 \tag{1}
\]
所以，若短模数系数均以某个固定次对数为界，则至少有 $N^b/L^{4A+22}$ 个绝对值超过 $L^{-10}$ 的长模数系数。反过来，若长模数中这样的系数不足 $N^{1/4+\Delta/2}$ 个，则任意固定高次对数阈值以上的短模数系数都必须占有上述规模的倒数质量，至多损失因子 2。

第一项由线性筛在极限 $s=2$ 附近的一个严格增益得到。第二项另用一个与所有短模数近似正交、在空标签上恰为 1 的检验函数。估计的关键是只需要检验函数与各列相乘。**尚未排除 (1) 的两种可能，故未解决冻结命题。** $\Delta$ 由一个严格正的定积分选取，未将 $.00001$ 当作已验证的增益。

## 2　使用的分布和线性筛

令 $g_\ell=1/(\ell-1)$ 对不整除 $N$ 的素数成立，整除 $N$ 的素数令 $g_\ell=0$。按平方自由整数乘法展开。记
\[
 V(z)=\prod_{\ell<z}(1-g_\ell),\qquad
 R(m)=\#\{p:m\mid n_p\}-P/\varphi(m)\qquad((m,N)=1).
\]
设 $0<c_1\le t\le c_2$，其中 $c_1,c_2$ 固定。由 Mertens 公式，
\[
 V(N^t)=(1+o(1))\,\frac{\mathfrak C_N}{tL},\quad
 \mathfrak C_N=e^{-\gamma}W\prod_{\ell\nmid N}
            \left(1-\frac1{(\ell-1)^2}\right)\asymp W .
\]
这里和下文乘积中的 $\ell$ 为素数。$N$ 偶保证 $2$ 不在最后乘积中。大于 $N^{c_1}$ 且整除 $N$ 的素数至多 $1/c_1$ 个，故以上近似一致。取 $B_N=P\mathfrak C_N/L\asymp H$。

[Rosser–Iwaniec 线性筛，Suzuki 讲义定理 14.8](https://www.suzuyu1729.com/notes/NagoyaSeminar2022/RosserIwaniec.pdf#page=98) 适用于此处。维数一的乘积上界
$\prod_{w\le\ell<z}(1-g_\ell)^{-1}\le(\log z/\log w)(1+C/\log w)$ 对所有 $2\le w\le z$ 一致成立，因为删除整除 $N$ 的素数只会减小左边。以 $S_m(z)$ 表示 $m\mid n_p$ 且 $n_p$ 不含 $<z$ 的素因子的行数。对 $(m,N)=1$，$m$ 的素因子均 $\ge z$，可直接对 $\mathcal A$ 中被 $m$ 整除的子序列使用该筛。当 $D\ge z$ 且 $s=\log D/\log z$ 留在固定有界区间时，有
\[
 Pg_m V(z)(f(s)-o(1))-\mathcal E
 \ \le\ S_m(z)\ \le\
 Pg_m V(z)(F(s)+o(1))+\mathcal E,\qquad
 \mathcal E\le\sum_{\substack{a\le D\\ a\mid\prod_{\ell<z,\ell\nmid N}\ell}}|R(ma)|.
 \tag{2}
\]
$f,F$ 仅在这一筛法中分别表示上下筛函数中的下界、上界。其标准归一化为 $f=0$ 在 $s\le2$，$F(s)=2e^\gamma/s$ 在 $1\le s\le3$，且 $f\le1\le F$，
\[
 (sf(s))'=F(s-1)\ (s>2),\qquad (sF(s))'=f(s-1)\ (s>3).
 \tag{3}
\]
特别地 $f$ 在 $(2,\infty)$ 严格增加。确实 $sf'(s)=F(s-1)-f(s)\ge0$。若在开区间内恒定，则其值与 $F(s-1)$ 均等于 1。反复用 (3) 平移回去会迫使 $F=1$ 在 $(1,3)$ 的某个开区间恒成立，不可能。

普通应用取 $D=N^{1/2}/(mL^C)$，$C$ 足够大，按 [Bombieri–Vinogradov 定理](https://ford126.web.illinois.edu/sieve2023.pdf#page=35) 求和。另在指定的两素数分支和第 4 节采用 [Maynard 定理 1.2](https://arxiv.org/pdf/2006.08250#page=3)，选
\[
 \delta=.0005,\quad Q_1=x^{.3875},\quad Q_2=x^{.045},\quad Q_3=x^{.068}.
\]
指数和为 $.5005$，满足 $.02<.045<.0465$ 和 $.061<.068<.071$。对 $x=N/3,2N/3$ 均取定理嵌套上确界中的 $b'=N\bmod q_1q_2,\ a'=N\bmod q_1q_2q_3$。$b'$ 与 $q_3$ 无关，允许平移量随 $N$ 变化。因此对所有互素于 $N$ 且可拆成三个因子的模数，只要各因子在这两个端点分别小于等于 $Q_i$，就有
\[
 \sum_m |R(m)|\ll_J N/L^J
 \tag{4}
\]
对任意固定 $J$ 成立。每种模数选一次合适的分解即可。本文所有以 $N$ 写出的分解指数比上述相应的 $x$ 指数严格小。

## 3　两层 Buchstab 分解给出严格增益

定义两个指数区间
\[
 I=[.06785,.06799],\qquad J=[.04485,.04499],
 \qquad y=.06,\quad v=.04 .
\]
设 $0<\xi<10^{-4}$ 固定，$a=1/4-\xi$。全部分解中素数因子取不整除 $N$ 者。按最小素因子分类，
\[
 S_1(N^a)=S_1(N^y)-\sum_{N^y\le r<N^a} S_r(r).
 \tag{5}
\]
取 $t=\log_N r$。普通上筛给出和中各项主部 $B_N g_r F((.5-t)/t)/t$。这里只在 $a<.25$ 使用 (2)，故 $D\ge r$ 最终成立。对 $t\in I$ 的分支改用第二次精确分解
\[
 S_r(r)=S_r(N^v)-\sum_{N^v\le q<r}S_{rq}(q).
 \tag{6}
\]
前一项用普通上筛，后一项用下筛。若 $u=\log_N q\in J$，将下筛水平改为
\[
 D=N^{.5001}/(rq).
\]
在 (2) 的每个模数 $rqa'$ 中，$a'$ 指数至多 $.5001-.06785-.04485=.3874<.3875$，故 $a',q,r$ 正好可以使用 (4)。其余 $q$ 仍取普通水平。各次求和的总余项均为 $o(H)$，因为 $r$ 或 $r,q$ 是模数中依次最大的一个或两个素因子，(2) 的剩余因子严格小于它们。线性筛主项中的 $o(1)$ 也可统一求和，相关指数均远离零。

用 Mertens 公式在固定的指数区间把 $g_r,g_q$ 求和换成 $dt/t,du/u$ 积分，去掉整除 $N$ 的素数只产生 $o(1)$。普通 (6) 给出的上筛在主项上与直接上筛完全相同。确实，$t\in I$ 时 $(.5-t)/t>3$，由 (3) 得
\[
 \frac{F((.5-t)/v)}v-
 \int_v^t f\left(\frac{.5-t-u}{u}\right)\frac{du}{u^2}
 =\frac{F((.5-t)/t)}t.
\]
同理，
\[
 \frac{f(.5/y)}y-\int_y^a F\left(\frac{.5-t}{t}\right)\frac{dt}{t^2}
 =\frac{f(.5/a)}a\ge0 .
\]
改用提高后的水平时，(5) 和 (6) 中两个负号相乘，故增量为正。明确地
\[
 \frac{S_1(N^a)}{B_N}
 \ \ge\ \frac{f(.5/a)}a+\mathcal G-o(1),\qquad
 \mathcal G=
 \int_I\frac{dt}t\int_J
 \left[
 f\left(\frac{.5001-t-u}u\right)
 -f\left(\frac{.5-t-u}u\right)
 \right]\frac{du}{u^2}>0 .
 \tag{7}
\]
严格性来自两个自变量都大于 2，且两个区间长度均为正。这个增益极小，不能直接把 $.0001$ 加到素因子门槛上。

最后把门槛从 $N^{1/4-\xi}$ 提高到 $N^{1/4+\xi}$ 并包括等号。至多损失
$\sum_{N^{1/4-\xi}\le r\le N^{1/4+\xi}} S_r(r)$。对其中每个 $r$，取 $p=N-rm$。在 $m$ 上先对每个 $\ell\le N^{.001}$ 禁去使 $p=0\bmod\ell$ 的类，再对 $\ell\nmid N$ 禁去 $m=0\bmod\ell$。用 r8mixed.md 第 1 节的周期上筛得
$S_r(r)\ll H/r$，因为两个筛乘积分别为 $O(1/L)$ 与 $O(W/L)$，周期余项 $O(N^{.12})$ 可吸收。常数与 $\xi$ 无关，故总损失至多 $(C_*\xi+o(1))B_N$。取
\[
 0<\Delta=\xi\le\min(10^{-5},\mathcal G/(4(1+C_*))).
\]
(7) 即得定理第一项。只用了固定的素数区间和随 $N$ 变化的互素剩余类。

## 4　非对称检验函数

下面实际对更宽的 $d\le N^{.25001}$ 构造一次与各列的矩估计。记 $x_\ell(p)=\mathbf 1_{\ell\mid n_p}$，$x_d=\prod_{\ell\mid d}x_\ell$。在辅助乘积模型中，各 $x_\ell$ 独立，成功概率 $g_\ell$。对不整除 $N$ 的素数置
\[
 B_\ell=(g_\ell-x_\ell)/(1-g_\ell),\quad
 h_\ell=1/(\ell-2),\quad
 B_d=\prod_{\ell\mid d}B_\ell,\quad h_d=\prod_{\ell\mid d} h_\ell .
\]
$B_\ell$ 均值为零，平方均值为 $h_\ell$，各 $B_d$ 正交。在空标签行上，对只使用标签范围内素因子的 $d$ 有 $B_d=h_d$。

取 $\mathcal T$ 为 $t=qrw$，三个素数的指数分别在 $J,I,[.13732,.13734]$，且 $(t,N)=1$。于是
$.25002\le\log_N t\le.25032$。令
\[
 U=\frac{\sum_{t\in\mathcal T} B_t}{\sum_{t\in\mathcal T} h_t}.
\]
Mertens 公式给出分母有固定正下界。任一实际行在每带中命中的素数个数有绝对常数上界，其余项的绝对值之和至多是该带的 $\sum h_\ell=O(1)$。三带求和可分解为三个和的乘积，故 $|U(p)|\le C$ 一致成立。

取 $D_0=N^{.000001}$，$\mathcal R$ 为所有不超过 $D_0$ 且互素于 $N$ 的平方自由数，另置
\[
 G=\sum_{a\in\mathcal R}h_a,\qquad
 S=\frac1G\sum_{a\in\mathcal R}B_a,\qquad
 T=SU .
\]
有 $G\gg L/W$。事实上，只用 $\ell\le D_0^{1/4}$ 的可用素数形成任意平方自由乘积，全部 $h$ 的和由 Mertens 公式为 $\asymp L/W$。按 $h$ 归一化后，$\log a$ 的期望至多
$\sum_{2<\ell\le D_0^{1/4}}\log\ell/(\ell-1)\le(\log D_0)/3$ 对充分大 $N$ 成立。故截到 $D_0$ 至少保留三分之二质量。

在空标签行 $T(p)=1$。在乘积模型中，$\mathbb E S^2=1/G$，且对每个合法 $d\le N^{.25001}$，
\[
 \mathbb E(x_d T)=0.
\]
因为 $t>d$，至少有一个 $t$ 的素因子不整除 $d$，也不可能整除 $a\in\mathcal R$。取该坐标的均值即可。

将两个模型比较，实际行满足
\[
 \sum_p T(p)^2\ll H,\qquad
 \sum_{d\le N^{.25001}}\left|R_d^*\right|\ll_J N/L^J\quad
 (\text{任意固定 }J>0),\qquad
 R_d^*=\sum_{p:\ d\mid n_p}T(p).
 \tag{8}
\]
这里 $d$ 只遍历合法模数。以下给出余项的完整核算。

设 $\tau(m)$ 表示正因子个数。展开 $S=\sum_{a\in\mathcal R}s_a x_a$，则
\[
 |s_a|\le \frac1G\prod_{\ell\mid a}(1-g_\ell)^{-1}
        \sum_{\substack{r\in\mathcal R\\ ar\in\mathcal R}} h_r\le \tau(a).
\]
$U=\sum_e u_e x_e$ 中 $e$ 取备用模数的因子。每个 $|u_e|$ 也为 $O(1)$，因为缺失的带只贡献相应的 $\sum h_\ell$，已选因子每个贡献至多 2。$\|S\|_\infty$ 在行 $n_p$ 上至多 $\tau(n_p)^2$。$S^2$ 的每个模数 $m=[a,a']\le D_0^2$，总系数绝对值至多 $\tau(m)^4$。故可用 BV 将 $\sum_p S(p)^2$ 与 $P/G$ 比较，再用 $|U|\ll1$ 即得第一式。

对于 $x_d S U$，每一项的模数为 $m=[d,a,e]$，其中 $e\mid qrw$。无论 $e$ 是否完整，都令 $q_2$ 等于 $q$ 或 1、$q_3$ 等于 $r$ 或 1，具体取决于 $q,r$ 是否在 $e$ 中。则
\[
 q_1=m/(q_2q_3)\le d a w
 \le N^{.25001+.000001+.13734}=N^{.387351}.
\]
因此 (4) 可用。对固定 $m$，所有 $d,a,e$ 都是其因子，累加绝对系数至多 $C\tau(m)^4$。没有使用把最小公倍数当成乘积的假设。

两处的因子权重均可吸收。对相应模数 $m$ 有 $|R(m)|\ll N\tau(m)/m$，故柯西不等式给出
\[
 \sum_m \tau(m)^4|R(m)|
 \ll \left(\sum_m |R(m)|\right)^{1/2}
     \left(N\sum_{m\le N}\tau(m)^9/m\right)^{1/2}.
\]
右侧第二个和只损失固定次对数，第一项可取任意次对数节省。这里用到 $\sum_{m\le N}\tau(m)^j/m\ll_j L^{2^j}$ 对固定正整数 $j$ 成立，直接把和上界为欧拉乘积，局部因子 $1+2^j/\ell+O_j(\ell^{-2})$ 即可。这证明 (8)。同一求和也给出 $|R_d^*|\ll (N/d)\tau(d)^2 L^4$，因为可用 $|T(p)|\ll\tau(n_p)^2$ 后按 $n_p=dm$ 计数。对 $R_d^*$ 再用上述柯西吸收法，可得
\[
 \sum_{d\le N^{.25001}}d |R_d^*|^2
 \ll_J N^2/L^J.
 \tag{9}
\]
具体地，先用逐项界把左边压到 $O(NL^4\sum_d \tau(d)^2 |R_d^*|)$，再对这最后一和用 (8) 与 $\sum_d \tau(d)^4 |R_d^*|\ll NL^4\sum_d\tau(d)^6/d$。

## 5　能量与截断

若支撑全部在 $d\le N^b$ 且 $\sum |w_d|^2/d\le L^A$，(9) 给出
\[
 \left|\sum_p T(p)F_p\right|
 =\left|\sum_d w_d R_d^*\right|=o(H).
\]
设空标签数为 $Z$。每个空标签行有 $F_p=T(p)=1$，故由 (8)
\[
 Z\le o(H)+O(\sqrt{HE}).
\]
另一方面，第 3 节给出至少 $c_0H$ 个没有 $\le N^b$ 因子的行，在这些行上 $F_p=1$。因此 $Z+E\ge c_0 H$，合并即得 $E\gg H$。这一步不需要另算粗半素数的数目。

现在允许全部权重，将 $d\le N^b,\ |w_d|\le L^A$ 的列保留，其余清零，所得响应记为 $F'_p$。仍保留 $w_1=1$，且新权重满足第 2 项的假设（用 $2A+2$ 代替 $A$），故截断后的活跃能量 $E'\gg H$。令 $\mathcal D$ 为 (1) 两个和的模数之并，$M=\sum_{d\in\mathcal D}1/d$，$\mathcal P$ 为命中这些模数的行。则 $|\mathcal P|\le NM$，并且
\[
 |F'_p|\le L^A\tau(n_p),\qquad
 |F'_p-F_p|\le L^{-10}\tau(n_p)\quad(p\notin\mathcal P).
\]
因此
\[
 E'\le 2E+2L^{-20}\sum_{n\le N}\tau(n)^2
       +L^{2A}\sqrt{NM\sum_{n\le N}\tau(n)^4}
 \ll E+N L^{-16}+N L^{2A+8}\sqrt M .
\]
若 $E<2$，由 $H\ge N/L^2$ 得 $M\gg L^{-4A-20}$，特别是 (1) 成立。所有除数矩均可用第 4 节中的欧拉乘积粗界。此处只估计截断后的响应，即使被丢弃的原系数异常大也不影响这个步骤。

## 6　可以同时略去同一小整数覆盖的全部列

(1) 还有一个一致加强。任取正整数 $M\le N^{.0001}$，两项之和均只在 $(d,M)=1$ 上求和，结论仍成立，且充分大起点与 $M$ 无关。相应地，定理第二项也只需对 $(d,M)=1$ 的列假设支撑和平方矩界。其余列可以任意大，甚至使用原定的平方根预算。

证明时可先去掉 $M$ 中整除 $N$ 的素因子，再取平方自由核；对实际行及合法模数的互素条件均没有影响。将第 4 节的检验函数改为
\[
  T_M(p)=T(p)\,\mathbf1_{(n_p,M)=1}
        =T(p)\sum_{h\mid M}\mu(h)x_h(p).
\]
空标签上仍为 1，平方和不增。辅助乘积模型中的零均值不受影响，因 $t$ 中每个素因子都比 $M$ 大。现在模数为 $[d,a,e,h]$，$q_1$ 最大指数为 $.387451<.3875$，另外两因子沿用原分配。总系数绝对值至多 $C\tau(m)^5$，只比原估计多一个因子函数，仍可取任意对数节省。(8)、(9) 因而对所有 $M$ 一致成立，这里的“一致”表示每次固定一个 $M$ 时估计常数相同，不要求把逐列关于 $M$ 的上确界放进求和。

只看满足 $(n_p,M)=1$ 的行，全部与 $M$ 不互素的列消失。第 3 节给出的全部粗糙行以及每个空标签行都还在。于是第 5 节对这些行原样适用，包括对截断权重的估计。特别是少量小素因子若乘积在上述预算内，其全部倍数列即使拥有任意大的系数，也不能单独消除此障碍。


## 7　巨系数必须逼近四分之一次方，或者已有大量更长的系数

本节把第 4 节的非对称检验与 r8mixed.md 第 8 节的逐行矩阵估计结合。令 $b=1/4+\Delta$ 保持不变。**任取** $0<\beta_0<1/4$ 和固定常数 $A_0\ge1$，不限制 $d\le N^{\beta_0}$ 的任何系数。存在只依赖这些参数的常数 $\eta,c,\epsilon>0$，使每个充分大偶数上，若 $E< cH$，则
\[
 \sum_{\substack{N^{\beta_0}<d\le N^b,\ |w_d|>A_0\\
                         P^-(d)>N^\eta}}\frac1d
 +\sum_{\substack{d>N^b,\ |w_d|>\epsilon\\
                         P^-(d)>N^\eta}}\frac1d
 \ \ge c .
 \tag{10}
\]
$P^-(d)$ 为最小素因子。所有求和均只取合法模数。特别是，如果第二项小于 $c/2$，则第一项至少有 $(c/2)N^{\beta_0}$ 个不同的系数，且每个都超过事先指定的常数阈值。如果第一项小于 $c/2$，则第二项至少有 $(c/2)N^{1/4+\Delta}$ 个不同的系数。这里 $A_0$ 可以任意大，但不能直接设为随 $N$ 趋于无穷的函数。(1) 的阈值可以增长，位置和质量结论则较弱。

### 7.1　行与列的选择

先选充分小的固定 $\eta>0$，令 $Y=N^\eta,\ k=\lceil1/\eta\rceil$，只观察 $P^-(n_p)>Y$ 的粗糙行。这里对 1 约定 $P^-(1)=+\infty$。对粗糙的平方自由模数沿用
\[
 X=P\prod_{\ell\le Y}(1-g_\ell)=(1+o(1))B_N/\eta,\qquad
 \sum_{d\le N}g_d\le\sum_{d\le N}h_d\le G_0=C/\eta .
\]
两和只含与 $N$ 互素的粗糙平方自由数。$C$ 可取绝对常数。每个粗糙行至多命中 $2^k$ 个这样的模数。粗糙行总数为 $O(X)$。

反设对于此 $\eta$ 不存在 (10) 所述的 $c,\epsilon$。沿 $N\to\infty$ 可取 $E=o(H)$，且令阈值 $\epsilon_N\to0$ 时 (10) 左侧仍为 $o(1)$，例如逐次取 $c=\epsilon=1/j$ 的任意大反例。记两项的模数之并为 $\mathcal B$，则 $\sum_{u\in\mathcal B}g_u=o(1)$，因为 $g_u=(1+o(1))/u$ 对粗糙模数一致成立。

记 $\mathcal L$ 为 $d\le N^{\beta_0}$ 的粗糙合法模数，$\mathcal D$ 为 $d\le N^b$ 的粗糙合法模数。沿用第 4 节的 $U=\sum_{e\in\mathcal V}u_e x_e$，$\mathcal V$ 为所有备用模数的因子。这里只使用 $U$，不再乘小筛多项式 $S$。选 $\eta<.001$，于是 $\mathcal V$ 中的模数全部粗糙。只需要两组矩
\[
 [d,d']\quad(d,d'\in\mathcal L),\qquad
 [d,e]\quad(d\in\mathcal D,\ e\in\mathcal V).
 \tag{11}
\]
第一组指数至多 $2\beta_0<.5$。第二组仍由第 4 节的分解控制，第一因子指数至多 $.25001+.13734=.38735$。整个证明没有对两个中段模数 $N^{\beta_0}<d,d'\le N^b$ 的乘积要求分布估计。

### 7.2　保留任意大系数需要的两个一致估计

记 $C_Y(m)$ 为粗糙行中 $m\mid n_p$ 的次数。对 (11) 中的不同模数，除去总 $g$ 质量为 $o(1)$ 的一组后有
\[
 |C_Y(m)/X-g_m|\le \delta g_m,\qquad
  \delta=\exp(-c_{\beta_0}\eta^{-1}\log(1/\eta)).
 \tag{12}
\]
这里取充分小的固定 $c_{\beta_0}>0$。具体用 r8mixed.md 第 7、8.2 节的分组 Bonferroni 上下筛，留给小筛的指数取
$\sigma=\min(10^{-5},(.5-2\beta_0)/2)$，截断参数 $K=\lfloor\sigma/(8\eta)\rfloor$。小筛增加的模数至多 $N^\sigma$，第一组走 BV，第二组把小模数并入 $q_1$ 后仍满足 (4)。每个新模数按素因子是否大于 $Y$ 唯一拆分。主项相对误差由各组阶乘尾和控制，至多 $\delta/2$。将余项超过 $\delta Xg_m/2$ 的不同 $m$ 除去，其 $g$ 质量为 $o(1)$。还对所有粗糙平方自由 $m\le N^{.76}$ 使用
$C_Y(m)\le C_1Xg_m$，这是 r8mixed.md 第 8.2 节 (7) 的双禁类周期上筛，$C_1$ 为绝对常数。

初始标记 $\mathcal B$ 和 (12) 除去的全部模数。固定小常数 $\alpha>0$，依次从 $k-1$ 个素因子降到零个，把已标记模数的真因子 $s$ 中满足
$\sum_{u\ \mathrm{已标记},\ s\mid u,\ u>s}g_u>\alpha g_s$
者也标记。每层增加的质量至多为已有质量的 $2^k/\alpha$ 倍，最终标记集 $\mathcal M$ 的质量仍为 $o(1)$。特别是 1 未标记。删去所有命中标记模数的行，剩余行记为 $R$。因 $\mathcal M$ 的每个模数均至多 $N^{.50033}$，按周期上筛，删行数为 $o(X)=o(H)$，最后一个等号使用 $\eta$ 固定。

留下 $\mathcal D$ 中没有任何标记因子的列，记为 $\mathcal D'$，令 $\mathcal L'=\mathcal L\cap\mathcal D'$。记
$\bar K_{de}=X^{-1}\sum_{p\in R}x_d(p)x_e(p)$。下列两个估计同时成立，
\[
 \begin{split}
 \sum_{d'\in\mathcal L'}|\bar K_{dd'}-g_{[d,d']}|
   &\le \lambda g_d\qquad(d\in\mathcal L'),\\
 \sum_{e\in\mathcal V}|\bar K_{de}-g_{[d,e]}|
   &\le \lambda g_d\qquad(d\in\mathcal D'),\\
 \lambda&=2^kG_0\delta+2^k\alpha+C_1\,4^k\alpha .
 \end{split}
 \tag{13}
\]
第二行刻意保留**全部**检验列。为核查，固定留下的 $d$。未标记的最小公倍数使用 (12)，对另一列求和有 $\sum_e g_{[d,e]}\le2^kG_0g_d$。已标记的最小公倍数均为 $d$ 的真倍数，每个对应至多 $2^k$ 个 $e$，其模型总质量至多 $2^k\alpha g_d$，且实际命中为零。至于删行，对每个标记 $u$ 按 $s=(d,u)$ 分类。$s$ 未标记且 $s<u$，故
\[
 \sum_{u\in\mathcal M}\frac{C_Y([d,u])}{X}
 \le C_1g_d\sum_{s\mid d}\frac1{g_s}
          \sum_{\substack{u\in\mathcal M\\ s\mid u,\ s<u}}g_u
 \le C_1 2^k\alpha g_d .
\]
最大指数 $.25001+.50033<.76$，而每行至多命中 $2^k$ 个检验列。得 (13)。

### 7.3　先控制短列的范数，再对其余列只做一次检验

在 $R$ 上写
\[
 V_p=\sum_{d\in\mathcal D'}w_d x_d(p)=L_p+M_p ,
\]
其中 $L_p$ 为低段 $\mathcal L'$ 之和，$M_p$ 为其余中段之和。由于所有违反阈值的中段列已被标记，
\[
 |M_p|\le 2^k A_0,\qquad |V_p-F_p|\le 2^k\epsilon_N .
\]
全部空标签行的总数至多 $O(X)$，实际响应为 1，活跃行总能量为 $o(H)$。因此 $X^{-1}\sum_{p\in R}L_p^2\ll 1+4^k A_0^2$，这里常数不随 $\eta$ 改变。

设 $Q$ 为低段多项式在乘积模型中的均方。由 r8mixed.md 第 8.4 节的莫比乌斯反演范数界与 (13) 的第一行，
\[
 \sum_{d\in\mathcal L'}g_dw_d^2\le 2^{k+1}G_0 Q,\qquad
 |X^{-1}\sum_{p\in R}L_p^2-Q|\le 2^{k+1}G_0\lambda Q .
\]
选择 $\eta$ 充分小，再选 $\alpha$ 充分小，使 $2^{k+1}G_0\lambda\le1/2$。用柯西不等式并加上中段的贡献，
\[
 \sum_{d\in\mathcal D'}g_d|w_d|
 \ll 2^{2k}G_0(1+A_0).
 \tag{14}
\]
这一步允许低段一开始有任意大的实系数。

对每个 $d\in\mathcal D'$，有 $\sum_e u_e g_{[d,e]}=0$，因为第 4 节的零均值证明去掉 $S$ 后仍适用。由 (13) 第二行、$|u_e|\ll1$ 与 (14)，
\[
 \left|\sum_{p\in R}U(p)V_p\right|
 \ll X\lambda\,2^{2k}G_0(1+A_0).
 \tag{15}
\]
另一方面，按第 3 节取至少 $c_0H$ 个不含 $\le N^b$ 素因子的行。删去 $o(H)$ 行后，这些行仍有 $V_p=1$，所以非空标签的至多有 $o(H)$ 条，否则与 $E=o(H)$ 和 $|F_p-V_p|=o(1)$ 矛盾。因而 $R$ 至少保留 $(c_0-o(1))H$ 条空标签行。在这些行上 $V_p=U(p)=1$，在活跃行上 $\sum_{p\in R, A_p\ne\varnothing} V_p^2=o(H)$，且 $|U|\ll1$。故 (15) 的左侧至少为 $(c_0-o(1))H$。

选择常数时可先令 $\eta$ 足够小，再令 $\alpha$ 足够小，保证 (15) 右侧至多 $c_0H/2$。这是因为 $X/H\ll1/\eta$、$G_0\ll1/\eta$，而 $\delta$ 比任意固定的 $\exp(-C/\eta)$ 衰减更快。所有隐含常数都可以在选择 $\eta,\alpha$ 前固定。现在固定这两个常数再沿反例序列取极限即得矛盾，证明 (10)。

**形式化范围。** ForceDual.lean 的 cross 证明不对称检验的加权柯西界，active 证明从粗糙行数、空标签取值、检验内积和检验平方和推出活跃能量下界。trim、removed、touch 分别给出删列截断、删行四次矩控制与模数命中的并集计数。第 7 节另使用 MixedGram.lean 的 gram_error 所对应的有限矩阵估计。本文没有将线性筛、素数分布、参数选取和逐层标记全过程机检。


### 7.4　大系数之间还必须发生联合作用

(10) 可以进一步约束大系数如何配对。固定 $0<\rho\le10^{-5}$ 和 $A_0\ge1$。定义
\[
 \mathcal J=\{d\le N^b:P^-(d)>N^\eta,\ |w_d|>A_0\}.
\]
若 $m\le N^{.5-\rho}$，或 $m=a_1a_2a_3$ 且三个因子指数分别至多 $.3874,.04499,.06799$，称 $m$ 落入本节的分布估计范围。记 $\mathcal B_2$ 为 $[d,d']$ 在 $d,d'\in\mathcal J$ 上产生且不在上述范围内的**不同整数**。存在固定的 $\eta,c,\epsilon>0$，使每个充分大偶数上 $E<cH$ 蕴含
\[
 \sum_{m\in\mathcal B_2}\frac1m
 +\sum_{\substack{d>N^b,\ |w_d|>\epsilon\\P^-(d)>N^\eta}}\frac1d
 \ \ge c .
 \tag{16}
\]

证明沿用 7.1 至 7.3。将 $\mathcal L$ 直接改为 $\mathcal J$，把 $\mathcal B_2$ 与违反长列阈值的列共同作为最初标记。反设下它们的总 $g$ 质量仍为 $o(1)$。第一组矩中未预先标记的最小公倍数，可选 $\sigma=\min(10^{-5},\rho/2)$，经小筛扩展后仍在 BV 或 (4) 的范围内。未获分布估计的那部分矩已被标记，(13) 中照旧只计入模型质量。每个新标记的最小公倍数至多 $N^{2b}\le N^{.50002}$。现在 $M_p$ 包括所有不在 $\mathcal J$ 的保留短列，仍有 $|M_p|\le2^k A_0$，而 $\mathcal J$ 无须向下封闭。因此范数估计、(14) 与 (15) 及其矛盾全部成立。

若 (16) 的第二项小于 $c/2$，则第一项中有至少 $(c/2)N^{.5-\rho}$ 个不同最小公倍数。每一对产生它们的系数都超过 $A_0$，并且
\[
 d,d'>N^{.25-\Delta-\rho},\qquad
 \max(d,d')>N^{.25-\rho/2},\qquad
 (d,d')\le N^{2\Delta+\rho}.
\]
所以这一障碍必须涉及多对公因子较小的大系数。这里没有声称实际分布必定失效，只说明所用估计未能覆盖这些最小公倍数。

