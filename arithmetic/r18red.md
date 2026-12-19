# 同一替换素数能否同时出现两次

[前稿第 5 节](r17supply.md) 留下了一个相关性问题。低位四轴积对应一条外素数行，换掉其中任意一轴还要得到一条外素数行。若两次替换须使用**同一枚**高位素数，分别统计两次替换的供给就不够。本稿直接数五条外行同时成立的七元组。所用素数均为真素数，解析输入均为无条件定理。以下是纸笔推导，常数不保证有效。没有给出覆盖每个充分大 N 的结果。

## 1　任意固定组四元积的平均定理

设 $X$ 充分大，$R=X^{1/4}$，$L=\log X$。固定整数 $m\ge4$，固定一组互不相同的四元子集 $\mathcal E\subset\binom{[m]}4$，$k=|\mathcal E|\ge1$。写
$$
           P_E(\mathbf a)=\prod_{j\in E} a_j .
$$
各轴在 $I_j=[\alpha_j R,\beta_j R]$ 内，$0<\alpha_j<\beta_j$ 固定。中心区间 $\mathcal N\subset [X,2X]$，并假设对所取的全部整数轴及中心，$N-P_E(\mathbf a)$ 始终位于 $[cX,2X]$ 内，$c>0$ 固定。记 $\Lambda_*(n)=1_{n\ {\rm prime}}\log n$，
$$
 T(N)=\sum_{\mathbf a\in\prod I_j}
               \prod_{j=1}^m\Lambda_*(a_j)
               \prod_{E\in\mathcal E}\Lambda_*(N-P_E(\mathbf a)),
 \qquad B=\prod_j\sum_{a\in I_j}\Lambda_*(a)\asymp R^m .
$$
在模素数 p 的单位群内独立均匀选取 $m$ 个坐标，记
$$
 \nu_p(N)=\Pr\big(\exists E\in\mathcal E:\ P_E(\mathbf a)\equiv N\bmod p\big),
 \qquad
 \mathfrak S_{\mathcal E}(N)=\prod_p\frac{1-\nu_p(N)}{(1-1/p)^k}.
$$

**定理。** 对任意固定 $A>0$，
$$
       \sum_{N\in\mathcal N}|T(N)-B\mathfrak S_{\mathcal E}(N)|
                      \ll_A X R^m L^{-A}.                            \tag{1}
$$
若要求轴素数两两不同，结论不变。若所有局部因子均非零，$\mathfrak S_{\mathcal E}(N)\asymp_{\mathcal E} S(N)^k$，其中 $S(N)$ 采用 [r15twin](r15twin.md) 含 2 的奇异级数。由 (1)，给定任意 $A,D>0$，除 $O_{A,D}(X/L^A)$ 个中心外都有 $T(N)/B=\mathfrak S_{\mathcal E}(N)+O(L^{-D})$。这里每一组轴箱及每个超图须事先指定。允许对固定对数幂个选择取并集，只要后文的箱长、支撑等常数统一，或归一化仅损失固定对数幂。

## 2　外行可一次全部换成同一个模型

取整数 $T_0\in[3X,4X]$，使 $w=\exp((\log T_0)^{1/10})$ 不是整数。这样的 $T_0$ 存在，因为该函数严格递增而在此段上的变化量是 $X^{o(1)}$。令
$$
 W=\prod_{p\le w} p,\qquad C(n)=\frac{W}{\varphi(W)}1_{(n,W)=1}.
$$
以下外行函数在 $[1,T_0]$ 外都补零。更一般地，对任意模长不超过 1 的中心权 $b(N)$、模长不超过 $L^{B_0}$ 的轴权 $\theta(\mathbf a)$，$B_0$ 固定，有
$$
 \left|\sum_{N\in\mathcal N} b(N)\sum_{\mathbf a\in\prod I_j}
  \theta(\mathbf a)
    \left(\prod_E\Lambda_*(N-P_E(\mathbf a))
              -\prod_E C(N-P_E(\mathbf a))\right)\right|
       \ll_{A,B_0} X R^m L^{-A}.                                    \tag{2}
$$
允许轴权同时依赖全部轴，允许中心权逐中心任选。没有允许任意联合权 $\theta(N,\mathbf a)$。从 (2) 到 (1) 先取实际轴素数权，再取每个中心上差值的符号，最后按第 6 节计算模型。

使用的外部素数均匀性是，对任意固定 $j\ge2$ 和 $D>0$，
$$
        \|\Lambda_*-C\|_{U^j[T_0]}\ll_{j,D}L^{-D}.                 \tag{3}
$$
这里采用区间归一化的 Gowers 范数。为核对节省的强度，列出拼接细节。

* [Matthiesen、Teräväinen、Wang 命题 4.6](https://arxiv.org/pdf/2405.12190#page=12) 在所取 w 上给出 $\Lambda$ 与 Siegel 模型之间的 $O_j(\exp(-(\log w)^{c_j}))$ 界。这是文中注明的 Leng 定理特例。
* [Tao、Teräväinen 定理 2.5，式 (2.9)](https://arxiv.org/pdf/2107.02158#page=9) 给出该修正项的 $U^j$ 界 $O_j(q_{\rm exc}^{-c_j'})$，其中 $q_{\rm exc}$ 为例外实特征导子。用的是该式**第一重**界。由 Siegel 定理，$1-\beta\gg_\tau q_{\rm exc}^{-\tau}$ 对任意固定 $\tau>0$ 成立，而 $1-\beta\ll1/\log w$。故 $q_{\rm exc}^{-c_j'}\ll_{j,D} L^{-D}$，只需把 $\tau$ 取得足够小。常数的非有效性来自这一步。
* 这两篇文章的素数截断端点一致，因为 w 非整数。零点检测的常数若不同，可取 Tao、Teräväinen 定义 2.1 里的常数充分小。两边都检测到时由唯一性使用同一个修正。仅前一篇检测到时，$1-\beta\gg1/\log w$，故在 $n\ge\sqrt{T_0}$ 上 $n^{\beta-1}\ll\exp(-c(\log T_0)^{9/10})$。小于 $\sqrt{T_0}$ 的部分及把 $\Lambda$ 换成 $\Lambda_*$ 所去掉的高次幂均只占 $O(T_0^{-1/2}L)$ 的比例，权限于对数幂。按立方体的第一个顶点计数，对任意固定阶的范数都是幂节省。由此得 (3)。

## 3　把多轴积切成单变量多项式

取一个固定的正整数向量 $\mathbf v$，使 $P_E(\mathbf v)$ 两两不同。可直接取 m 枚不同的素数，利用唯一分解。令 $K=\lfloor R\rfloor$，对任何支撑在轴箱内的函数 G 有精确恒等式
$$
      \sum_{\mathbf a}G(\mathbf a)
           =\sum_{\mathbf u\in\mathbb Z^m}
                 \mathbb E_{1\le z\le K}G(\mathbf u+\mathbf v z).
$$
对任何 z 都是一次平移，右边只有 $O_{\mathbf v}(R^m)$ 个可能的 $\mathbf u$。因此可逐个偏移处理。记
$$
                 Q_i(z)=-P_{E_i}(\mathbf u+\mathbf v z)
$$
并置 $Q_0=0$。所有 $Q_i-Q_{i'}$，$i\ne i'$，都恰为四次，而且最高项系数属于同一个固定的非零整数集合。低次系数可以随 X 增大。

将 (2) 的两积之差逐因子展开，每一项至少有一处是 $\Lambda_*-C$。按这一处编号为 1。将 $\Lambda_*,C,\Lambda_*-C$ 同除以 $O(L)$ 的统一上界，得到模长不超过 1 的函数 $f_i$，$f_0$ 为中心权（在 $\mathcal N$ 外为零）。将轴箱指示及轴权归一化为 $|\omega(z)|\le1$。只需对任意固定 $B_1>0$ 证明
$$
   \left|\mathbb E_{z\in[K]}\omega(z)
             \sum_n\prod_{i=0}^k f_i(n+Q_i(z))\right|
            \ll_{B_1} T_0 L^{-B_1}.                               \tag{4}
$$
归一化的损失及固定 k 项展开都可以由 $B_1$ 吸收。


## 4　首项不同为何足够

这里用 Kravitz、Kuca、Leng 的两条中间定理（下称 KKL）。若直接套用其定理 1.6，低次系数统一有界的条件可能失败。下面将两次调用分开，避免这个问题。

**单变量估计。** 设 $0<\delta<1/2$，$\delta\ge L^{-B_2}$，$B_2$ 任意固定。令 $g_0,\dots,g_k$ 为支撑在 $[T_0]$ 的模长至多 1 的函数。若
$$
 \left|\sum_n\mathbb E_{z\in[K]}
     \prod_{i=0}^k g_i(n+Q_i(z))\right|\ge \delta T_0,               \tag{5}
$$
则对某固定整数 $j\ge2$ 有
$$
                     \|g_1\|_{U^j[T_0]}\gg \delta^{C_1}.           \tag{6}
$$
阶数有统一的常数上界。常数仅依赖 k、各固定首项系数及 $K^4\asymp T_0$ 的比较常数。充分大 X 的门槛可依赖 $B_2$。

首先用 [KKL 命题 4.9，式 (34)](https://arxiv.org/pdf/2407.08636#page=33)。该命题允许任意低次系数，所需的是多项式本质不同，此处 1 号的次数也是最高次数。按 [KKL 第 9 节的连接方式](https://arxiv.org/pdf/2407.08636#page=59) 取 $H=M=\lfloor c_1\delta^{C_2}K\rfloor$，$C_2$ 固定充分大，$c_1$ 充分小。得到有界数目的非零多重线性多项式 $D_b(\mathbf h)$，次数至多 3，满足
$$
  \mathbb E_{\mathbf h\in[\pm H]^r}
      \|g_1\|_{D_1(\mathbf h)[\pm M],\,\dots,\,D_s(\mathbf h)[\pm M]}^{2^s}
                    \gg \delta^{C_3} T_0.                         \tag{7}
$$
箱范数采用 KKL 的未归一化约定，基点求和、每个方向独立取两点之差并平均。式 (34) 的最后一个结论特别重要。若 $\mathbf h^{\mathbf u}$ 的系数非零，它等于 $(|\mathbf u|+1)!$ 乘某个 $Q_1-Q_i$ 的**最高项系数**，该差次数正好是 $|\mathbf u|+1$。故所有出现的项均有 $|\mathbf u|=3$。特别地 $r\ge3$，这些系数有固定常数上界 V，不依赖偏移 $\mathbf u$ 或 X。这里式 (34) 的多重下标与第 3 节的直线偏移为两组不同的变量。

再用 [KKL 定理 1.10](https://arxiv.org/pdf/2407.08636#page=7)，以 3 为该定理的次数参数，取 $V$ 如上。$H^3MV\le T_0$ 由选取 $c_1$ 保证。该定理要求 H 超过 (7) 相对下界之倒数的某个固定幂，也成立，因为 H 至少为 $R/L^{O(1)}$。得到有界个箱方向，每个是下列某一多重集的一个副本，
$$
             E_b=\sum_{|\mathbf u|=3}\gamma_{b,\mathbf u}
                                 [\pm H^4],
$$
其中 $\gamma_{b,\mathbf u}$ 是 $D_b$ 相应系数，和按独立均匀变量相加的分布理解。各方向至少有一非零系数。原文定理 1.10 在此处将多重下标长度印成 d，本文按该文第 8 节式 (56) 和第 9 节实际使用的 r 个变量理解。另因偏移在各坐标相应的尺度内，有限次差分中出现的多项式值在固定倍数的 z 区间上均为 $O(T_0)$，统一放大支撑常数不改变对数节省。若总方向数为 l，输出为
$$
            \|g_1\|_{E_{b_1},\ldots,E_{b_l}}^{2^l}
                          \gg\delta^{C_4}T_0.                      \tag{8}
$$
这样在第二次调用中真正出现的系数只有 $\gamma$，直线偏移造成的巨大低次系数已经消失。

为说明 (8) 到 (6) 的尺度，取充分大的固定倍数 $P\asymp T_0$，在 $\mathbb Z/P\mathbb Z$ 中将函数补零，所有相关的箱平移都无绕回。写 $\sigma_b$ 为 $E_b$ 对应的概率质量函数。至少一项是等距的 $2H^4+1$ 个不同整数上的均匀分布，故 $\|\sigma_b\|_\infty\le(2H^4+1)^{-1}$。其差分分布相对于群上均匀测度的密度，Fourier 系数为 $|\sum_x\sigma_b(x)e(\xi x/P)|^2$，绝对值和为
$$
                  P\sum_x\sigma_b(x)^2\ll T_0/H^4\ll\delta^{-O(1)}.
$$
将 (8) 的每个方向按此展开。每一项是完整群上均匀立方体平均，另乘各步长的线性相位。相位可以放在原点和各单坐标顶点上。若 $l\ge2$，Gowers–Cauchy–Schwarz 及线性调制不改变 $U^l$ 范数，给出上界 $\|g_1\|_{U^l(\mathbb Z/P\mathbb Z)}^{2^l}$。若 $l=1$，用单个 Fourier 系数由 $U^2$ 控制。区间范数和群范数只差固定倍数，因为函数支撑在 $[T_0]$，P 的倍数已取得充分大，立方体不绕回。总损失仅为 $\delta^{-O(1)}$，这就证明了 (6)。

## 5　去掉轴权并升一阶

若 (4) 的左端至少 $\delta T_0$，对 z 用 Cauchy 去掉 $\omega$，展开 n 之和的模平方，令两基点之差为 h。得到
$$
 \delta^2 T_0^2\le
   \sum_{|h|<T_0}
     \left|\sum_n\mathbb E_{z\in[K]}
       \prod_{i=0}^k(\Delta_h f_i)(n+Q_i(z))\right|,
 \qquad
          \Delta_h f(x)=f(x)\overline{f(x+h)} .
$$
每项至多 $T_0$，故至少 $c_2\delta^2 T_0$ 个 h 满足 (5)，取 $g_i=\Delta_h f_i$，阈值换为 $c_2\delta^2$。对这些 h 用 (6)，在有界多种 j 中取一种仍保留正比例。依 Gowers 立方体定义，
$$
   \|f_1\|_{U^{j+1}[T_0]}^{2^{j+1}}
         \asymp_j \frac1{T_0}\sum_{|h|<T_0}
                      \|\Delta_h f_1\|_{U^j[T_0]}^{2^j}
         \gg \delta^{C_5}.
$$
比较常数来自不同阶的区间立方体计数。取 $\delta=L^{-B_1}$ 时，这与 (3) 对充分大的固定 D 矛盾。故 (4) 成立，进而得到 (2)。整个消权过程只花一次乘法差分，不要求七轴素数指示函数在斜线上有任何分布性质。


## 6　逐中心计算模型

固定 N。对每枚 $p\le w$，在 m 个模 p 单位的空间里，禁去至少一个 $P_E(\mathbf a)\equiv N\bmod p$ 的向量。因为全部轴素数都超过 w，所以模型积恰为避免这些事件的指示函数乘
$$
                \prod_{p\le w}(1-1/p)^{-k}\ll_k L^{k/10}.
$$
对平方自由 $d\mid W$，记 $\mathcal B_d$ 为每个 $p\mid d$ 都发生禁事件的单位向量剩余类。由中国剩余定理，
$$
   \#\mathcal B_d=\varphi(d)^m\prod_{p\mid d}\nu_p(N)
                     \le k^{\omega(d)}\varphi(d)^{m-1}.              \tag{9}
$$
这是因为给定一条四元积约束和其中三枚单位后，第四枚至多有一种选择。

以 $\mathfrak D=C_6\log L$ 附近相邻的奇偶两阶作 Bonferroni 截断。$C_6$ 允许依赖所求节省。涉及的模数至多
$$
                w^{\mathfrak D+2}=\exp(O(L^{1/10}\log L))=R^{o(1)} .
$$
令 $B_j=\sum_{a\in I_j}\Lambda_*(a)$，
$$
 Z_j(d)=\max_{(b,d)=1}
     \left|\sum_{\substack{a\in I_j\\a\equiv b\bmod d}}\Lambda_*(a)
                   -B_j/\varphi(d)\right|.
$$
按 [Bombieri–Vinogradov 定理，Maynard 式 (1.1)](https://arxiv.org/pdf/2006.07088#page=1) 的最大互素类版本及部分求和，在这些模数上，对任意固定 F 有 $\sum_d Z_j(d)\ll_F R L^{-F}$。若用式 (1.1) 的固定终点版本，在箱的两个端点以及部分求和的每个积分点先求和 d，积分点始终与 R 同阶。模数上界允许任意固定的对数余量。

在一个向量类里，将 m 个计数因子逐个替换为 $B_j/\varphi(d)$。未替换的每项由整数计数至多 $O(RL/\varphi(d))$，已替换的项也满足同一上界。结合 (9)，该 d 的所有误差总和至多
$$
   O_m\left(k^{\omega(d)}(RL)^{m-1}\sum_j Z_j(d)\right).            \tag{10}
$$
所以剩余类数目没有额外造成 d 的幂损失。因为 $k^{\omega(d)}\le L^{O_{k,C_6}(1)}$，先定 $C_6$ 再取 F 充分大，即使乘回模型系数后总误差仍为 $O_A(R^m L^{-A})$。

主项的容斥展开中，$\sum_{p\le w}\nu_p(N)\le k\sum_{p\le w}(p-1)^{-1}=O_k(\log L)$。由 $j!\ge(j/e)^j$，取 $C_6$ 充分大可使
$$
       \sum_{j\ge\mathfrak D-2}
         \frac{(\sum_{p\le w}\nu_p(N))^j}{j!}\ll_{A,k} L^{-A-k-2}.
$$
因而两侧截断给出同一模型值
$$
 B\prod_{p\le w}\frac{1-\nu_p(N)}{(1-1/p)^k}
                     +O_A(R^m L^{-A}).                             \tag{11}
$$
无论 N 如何选择，(10) 的上界一律有效。

若 $p\mid N$，局部因子为 $(1-1/p)^{-k}$。若 $p\nmid N$，任一指定四元积等于 N 的概率为 $1/(p-1)$，任意两个不同四元积同时等于 N 的概率为 $1/(p-1)^2$。后者只需固定其余坐标，分别解出两个集合各自独有的一枚坐标。这给出
$$
             \nu_p(N)=k/(p-1)+O_k(p^{-2})\quad(p\nmid N).
$$
所以此处的局部因子是 $1+O_k(p^{-2})$。$p>w$ 且整除 N 的各素数倒数之和至多 $O(L/(w\log w))$。补足 (11) 到完整乘积的误差可做到任意固定的负对数幂。若无零因子，由有限个小素数的最小正局部因子及 $S(N)\asymp N/\varphi(N)$（偶中心）得到第 1 节的比较。奇中心在 2 处的因子为零。结合 (2)，(1) 得证。最后，任两轴相同的元组数至多 $O_m(R^{m-1})$，单元组的权至多 $O(L^{m+k})$，故去掉这些元组不影响结论。

## 7　同一替换轴的三种复用方式

取 [r17supply 第 2 节](r17supply.md) 的尺度。$N\in[X,1.01X]$，四个低位轴 $a_i$ 在 $(.77,.78)R$ 中四个互不重叠的固定正宽度子箱内。高位轴来自 $(1.32,1.34)R$ 中互不重叠的固定正宽度子箱。写
$$
       P_0=a_1a_2a_3a_4,\qquad
       P_i=h_i\prod_{j\ne i}a_j\quad(1\le i\le4).
$$
同名高位轴只选**一枚**素数。三种方案是

| 替换轴 $(h_1,h_2,h_3,h_4)$ | 总轴数 m | 模素数上的可行性 |
|---|---:|---|
| $(h,h,g,k')$ | 7 | 任意偶 N |
| $(h,h,h,g)$ | 6 | 任意偶 N |
| $(h,h,h,h)$ | 5 | 偶 N 且 $N\not\equiv1\bmod3$ |

每种方案的五个积都是互不相同的四元集。对任一素数 p，若 $N\not\equiv1\bmod p$ 就把所有轴置为 1。若 $N\equiv1\bmod p$ 且 N 为偶数，则 $p\ge3$。前两种方案只须把 $a_4$ 和专用于第四次替换的轴都置为 2，其余置为 1，五个积全部等于 2。第三种在 $p\ge5$ 时把 $a_1,a_2$ 都置为 2，其余置为 1，五个积只可能是 2 或 4，在模 5 下也适用。模 3 时若 $N\equiv1$，则五个积只能全为 $-1$。但五积相乘是五轴总积的四次方，必为 1，矛盾。所有实际轴素数及外素数均远大于 3，因此最后这个障碍对真实行也绝对成立。

由 (1)，每种可行方案在 $[X,1.01X]$ 内除 $O_A(X/L^A)$ 个偶中心外，都有
$$
            \asymp S(N)^5 R^m/L^{m+5}                              \tag{12}
$$
个不同的真素数轴元组，使 $N-P_i$ 五个数同时为素数。每个因子的对数权都与 L 同阶。每一种替换的积及原积都在窗口内，低位两轴均可买、高低轴均不可买，且各元组内部的五行互不相同。若要求所有轴不整除 N，也自动成立。因为每枚轴都出现在某个积中，若它整除 N 就会整除该积对应的一枚远大于自己的真素数。

(12) 只是在数元组，不是已经选出同样多的互不复用外行。补充单点行、按共享容量分摊、将证书转化为全体合法权的能量下界，仍须另行论证。取有限个倍比小区间可覆盖 $[X,2X]$。本定理给出任意对数幂的例外节省，没有给出 $X^{1-\delta}$ 型的固定幂节省。


## 8　固定前缀后的二次矩，含单点行

这里给出独立于分配策略的加强。先把各轴尺度放宽为 $R^{d_j}$，其中 $d_j$ 为固定正整数，始终要求每个积所涉及的指数之和恰好是 4。各积仍为不同的平方自由单项式。令 $D=\sum_j d_j$。此时 (2) 保持成立，右边的 $R^m$ 换成 $R^D$。更允许在其中一项外行取 $\Lambda_*-C$，其余各项任取绝对值在固定对数幂内的函数（各自只依赖对应平移后的整数）。理由是第 3 节只须把轴替换为
$$
                    a_j=u_j+v_j z^{d_j}.
$$
对每一固定 z 仍是一次平移。偏移数量为 $O(R^D)$。所有四次最高项仍为不同的 $\prod_{j\in E}v_j$，第 4 至 5 节完全不变。此处 $v_j$ 是预先选的固定斜率，与下面遍历的素数 v 无关。

把若干轴指定为前缀 $\mathbf a$，其余轴为 $\mathbf y$，两组指数和分别为 $d_a,d_y$。若每一单项式都涉及至少一枚 y 轴，定义
$$
 D(N,\mathbf a)=\sum_{\mathbf y} \theta(\mathbf a,\mathbf y)
  \left(
    \prod_E\Lambda_*(N-P_E(\mathbf a,\mathbf y))
       -\prod_E C(N-P_E(\mathbf a,\mathbf y))
  \right)
$$
且 $|\theta|\le L^{B_0}$，$\theta$ 不依赖 N。则任意固定 A 均有
$$
       \sum_{N\in\mathcal N}\sum_{\mathbf a}
                      |D(N,\mathbf a)|^2
                \ll_{A,B_0} X R^{d_a+2d_y} L^{-A}.                 \tag{13}
$$
将平方展开为两个共用前缀的副本，分别标记 $\mathbf y,\mathbf y'$。不同副本的单项式含至少一个不同的坐标编号，故全体单项式依旧互异。逐积伸缩展开差后，至少有一处 $\Lambda_*-C$，故按本节首段即得 (13)。即使两个轴碰巧数值相同，也没有改变多项式的最高项条件。若有一项只涉及前缀，两个副本中的该单项式会重合，不能直接这样推。

**单点行。** 对第 7 节任意一个轴箱内的素数 q，选择 $v\asymp R^3$ 的固定正宽度素数箱，使 $qv\in(.45X,.52X)$。必要时把 q 箱先分成有限个固定小箱。写 $B_v=\sum_v\Lambda_*(v)\asymp R^3$（v 限于该箱）。令
$$
             U_q(N)=\sum_v\Lambda_*(v)\Lambda_*(N-qv).
$$
对于 $(N,q)=1$，逐个 N、q 有
$$
        \sum_v\Lambda_*(v)C(N-qv)=B_v S(N)+O_F(R^3 L^{-F})         \tag{14}
$$
对任意 F 成立。事实上 $q>w$，对 $p\le w$ 只须禁掉类 $v\equiv N/q\bmod p$，若 $p\mid N$ 则不禁单位类。与第 6 节相同的奇偶截断和 Bombieri–Vinogradov 最大类估计适用于 $R^3$ 尺度，每个截断模数至多涉及一个单位类。所得局部因子恰为 S 在 $p\le w$ 的因子。由于 q 大，完整局部修正中 q 处的差异也在尾项允许范围内。

在 (13) 取 $d_a=1,d_y=3$ 和单项式 $qv$。两个副本可直接取 $q=u_1+z,v=u_2+z^3,v'=u_3+2z^3$，最高次系数为 1 和 2。结合 (14) 及 Chebyshev，给定 $A,B,F>0$，除 $O_{A,B,F}(X/L^A)$ 个偶中心外，每个箱内至多 $O(R/L^B)$ 枚不整除 N 的轴素数 q 不满足
$$
                 U_q(N)=B_v S(N)+O(R^3 L^{-F}).                    \tag{15}
$$
这里先在 (13) 取节省大于 $A+B+2F$。于是每枚好轴都至少有 $\gg S(N)R^3/L^2$ 条单点配套。额外排除整除 N 的轴只需删去 $O(1)$ 枚。因 $v\asymp R^3>N^{1/3}$，这些确实是补数为两个不同素数的精确单点标签。对 (12) 而言，把含坏轴的所有元组直接删除，成本 $O(R^m/L^B)$，取 B 足够大即可。因此 (12) 可以同时附带所有单点供给。

## 9　Lean 核验到哪里

[QuarticAxes.lean](lean/QuarticAxes.lean) 的命名空间为 $\texttt{Xinghan.QuarticAxes}$。$\texttt{separate}$ 在 $\mathbb Z[X]$ 中核验不同四元集沿素数斜率的差恒为四次，最高项系数正是两组斜率乘积的差，允许任意整数偏移。$\texttt{ones}$、$\texttt{one\_free}$、$\texttt{common}$ 和 $\texttt{mod\_three}$ 分别核验全 1 解、有独用替换的解、全共用时模数至少为 5 的解、模 3 的精确充要条件。独用替换的解也允许两枚不同编号的高轴在局部取同一剩余类。

已经在 Lean 4.36.0 编译及逐项用 $\texttt{\#print axioms}$ 检查。这五项只依赖 $\texttt{propext}$、$\texttt{Classical.choice}$、$\texttt{Quot.sound}$。PET 与箱范数定理、Gowers 均匀性、进度类平均和本稿的解析推论都未在 Lean 中证明。


