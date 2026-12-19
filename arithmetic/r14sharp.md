# 频率衰减的首项与过渡带的第二项

本稿在 [r14reuse.md](r14reuse.md) 的量词下继续研究。下述解析与组合推导为纸笔结果，尚未全链机检，另列需要独立审查的第二项。只需首项时读至第三节即可。第七节解释如何在不假设中心典型性的条件下保留逐中心的价格估计。

## 1　结论和适用范围

允许任意固定序列 $0\le\lambda_j\le1,\ \lambda_0=1$。补数 n 的权为 $\prod_{q\mid n}\lambda_{v_q(n)-1}$，其中每枚不同素数各取一个因子。记
$$
 \begin{split}
 h(q)&=\frac{q-1}{q-2}\sum_{j\ge0}\lambda_j q^{-j},\quad
 b_q=\log h(q),\quad \kappa=1+\lambda_1,\\
 J(d)&=\prod_{q\mid d}h(q),\qquad
 P(y;N)=\prod_{\substack{3\le q\le y\\q\nmid N}}h(q),\qquad
 B=\frac23\,\frac H{\sqrt N} P(L;N).
 \end{split}
$$
这里 q 取奇素数。取主稿的 $L=\log N,\ H=S N/L^2$，保留其中奇异级数 S 的精确常数。主稿第 3 节的精度参数 $\lambda$ 与这里的复用序列 $(\lambda_j)$ 相互独立。令 $m(d)$ 为标签 d 的加权行数，$\mathcal E=\mathcal E_\lambda(\rho B)$ 为主稿定义的高频能量下确界。其中非空标签和门槛依照主稿，全部合法权仍满足 $w_1=1$，未改变乘积预算。固定 $0<\rho<1$，写
$$
 \alpha=\rho^{1/\kappa},\quad u=L^\alpha,\quad
 \ell=\log u,\quad M=\frac{u}{\ell^2},\qquad
 T=\log\rho+\log P(L;N).
$$
本稿 M 为过渡带内素数数目的基本量，与主稿第一节的同名字母含义不同。几何权对应 $\lambda_j=z^j$。

在全导子临界线输入 $\mathcal G$ 下，沿偶中心按自然密度有
$$
 \boxed{\displaystyle \log(H/\mathcal E)=u+o(u).}       \tag{A}
$$
含义是对任意固定容限 $\varepsilon>0$，允许偏差 $\varepsilon u$ 后结论在相对密度 1 的集合上成立。取四的倍数也一样。沿零能量的中心左边取正无穷。主稿式 (4) 尚不能决定首项常数。第四至六节另探索精确到 $o(M)$ 的次项。

## 2　需要的精度和典型中心

**提高前缀精度。** 主稿第 3 节 (7) 取相对误差 $O(\ell^{-6})$，使用 $k=3$ 的四类前缀和 $2/3+\epsilon$ 例外指数。对固定 $X\le N\le2X$，可在全部箱统一使用 $\eta=(\log\log X)^{-6}\asymp_\alpha\ell^{-6}$。给 N、m 分箱时令相对宽度为足够小的 $\eta$ 的常数倍，固定的两个 v 区间仍可夹住每个实际窗口。N 箱、m 箱的总数至多固定次对数。主稿中素数指数和 P 的光滑截断可始终用同一个固定函数。主项用带任意固定次对数节省的素数定理，积分尾和小导子仍有幂节省。部分求和控制与区间端点一致。对其余误差用平方平均时，把固定门槛换成 $\eta$ 至多损失 $\eta^{-2}$，对数权替换的相对误差 $O(1/\log X)=o(\eta)$。因此仍存在固定 $s,\delta>0$，在每个相应的倍长箱，最多 $O(DX^{-\delta})$ 个互素前缀不适用。必要时减小 $\delta$。具体可沿用主稿的 $\tau=\min(\epsilon,.01)/100,\ s=\tau/10$，对大于阈值的坏前缀用平方平均，归一化界仍为 $X^{2/3+2\tau+o(1)}$，再移除坏前缀比例超过 $X^{-\tau/2}$ 的中心即可。文中只取 $2/3+\epsilon$ 例外指数，未调用加强版。

**典型性。** 以下分别忽略前述前缀例外和不满足
$$
 \sum_{\substack{u<q\le L\\ q\mid N}}\frac1q\le\ell^{-5},
 \qquad
 \sum_{\substack{q\le u\\q\mid N}}\log q\le u/\ell^4                      \tag{B}
$$
的中心。后两笔左边在倍长区间的平均分别为 $O(1/u)$ 和 $O(\ell)$，由交换求和，第一笔可用 $\sum_{n>u}n^{-2}$，第二笔用素数定理分部求和。这里平均时取该箱对应 u 的最小值作下端、最大值作上端，二者比值趋于一。Markov 给出后两项例外比例 $O(\ell^5/u)=o(1)$。

**统一小素数估计。** 对每个奇素数有
$$
 \kappa/q\le b_q\le\kappa/q+O(q^{-2}),\qquad 1\le h(q)\le q.         \tag{C}
$$
下界由 $-\log(1-1/(q-1))\ge1/(q-1)$ 和 $\log(1+\lambda_1/q)\ge\lambda_1/q-1/(2q^2)$ 得到，连 $q=3$ 都适用。上界用 $\lambda_j\le1$ 估尾，$h(q)\le(q-1)(1-1/q)^{-1}/(q-2)=q/(q-2)$。依带误差的素数定理，$\vartheta(x)=x+O_A(x/\log^A x)$ 可取任意固定 A。分部求和得 $\sum_{q\le x}1/q=\log\log x+c+O_A(1/\log^A x)$。于是由 $\kappa\log\alpha=\log\rho$ 和 (B) 得
$$
 W_0:=\sum_{q\le u,\ q\nmid N}b_q=T+O(\ell^{-5}),\qquad
 \sum_{q\le u,\ q\nmid N}\log q=u+o(M).                               \tag{D}
$$
所有 q 均为奇素数。注意 $W_0-T$ 中删除的 $q\mid N,\ q\le u$ 项完全抵消。

## 3　独立的首项证明

用截断 Möbius 权 $w_e=\mu(e)$ 在允许列上，其他列为零。主稿第 2 节和第 5 节的计数原样适用，几何级数改为各轴 $\sum_j\lambda_j/q^j$。若超预算标签 d 达到门槛，则
$$
 \sqrt N<d\le C_\rho\sqrt N .
$$
一个有用的改进是这一段内 $|f_w(d)|\le C_\rho$，因为完整容斥为零，被截掉的列 e 对应 $d/e< C_\rho$ 的不同正整数。故不需按 $4^{\omega(d)}$ 计付损失。主稿 (9) 取 $\gamma=\eta$，大 a 尾的相对界可写为
$$
 X^{-\eta/2}\prod_{q\mid d}(1-q^{-1/2})^{-1}
 \le \exp\{-\eta\log X/2+O(\sqrt{\log X})\}=o(\eta/L^2).
$$
为此只需 $d\le N$ 至多有 $O(\log X)$ 枚不同因子，按大小排列第 j 枚至少 $j+1$，故 $\sum_{q\mid d}q^{-1/2}\ll\sqrt{\log X}$。这里不能仅用 $X^{o(1)}$ 吸收一个趋零的指数。小 a 的坏前缀计数仍为 $O(X^{1/2-\delta/2})$，其贡献 $O(HX^{-\delta/3})$ 可以忽略。其余达到门槛的超预算标签必须满足
$$
 \sum_{q\mid d}b_q\ge T-O(\eta).
$$

设 $t=u\ell/\kappa,\ D_*=C_\rho\sqrt N$。对所有与 N 互素的 $d\le D_*$ 用指数 Markov，把 $\prod_{q\mid d}\exp(tb_q)$ 展开为对无平方因子约数的非负和，估算倍数个数时用 $\lfloor D_*/j\rfloor\le D_*/j$。合格 d 数目的上界是
$$
 D_*\exp\{-tT+O(t\eta)\}
 \prod_{\substack{q\le D_*\\ q\nmid N}}
       \left(1+\frac{\exp(tb_q)-1}{q}\right).                        \tag{E}
$$
对 $q\le u$，取出 $tb_q-\log q$。其余的对数项在两侧为
$$
 R(q)=
 \begin{cases}
 \log(1+(q-1)e^{-tb_q}),&q\le u,\\
 \log(1+(e^{tb_q}-1)/q),&q>u.
 \end{cases}
$$

**首项的一个方向。** 由 (C)，当 $q\le u$ 时 $q e^{-tb_q}\le1$。当 $u<q\le2u$ 时 $e^{tb_q}/q\le e^{O(\ell/u)}$。故对前 $2u$ 内的素数，余项总共 $O(u/\ell)$。其余 $q>2u$ 有 $R(q)\ll\sqrt u/q$，合计 $O(\sqrt u\log L)=o(u)$。由 (D)，$t(W_0-T)=O(u/\ell^4)$，因此 (E) 至多为 $D_*\exp(-u+o(u))$。用主稿 (5) 的单标签上界 $O(H P(L;N)/\sqrt N)$，以及 $\log P(L;N)=O(\log\ell)$，加回异常贡献，得到 $\mathcal E\le H\exp(-u+o(u))$。

**首项的另一方向。** 取任意固定 $0<c<1$，取一个小轴积 $P=P_{\rm ax}=\prod_{3\le q\le(1+c)u,\ q\nmid N}q$。素数定理给出 $\log P\le(1+c+o(1))u$。把 $((1+c)u,L]$ 内的合格素数扩充为全部素数，以 (C) 和带余项的 Mertens 公式得
$$
 \log J(P)-T\ge -\log\rho-\kappa\log\left(\frac{\log L}{\ell+\log(1+c)}\right)+O(\ell^{-2})
 =\frac{\kappa\log(1+c)}{\ell}+O_c(\ell^{-2}).
$$
这一方向无需典型性 (B)。在主稿第 4 节取三枚大轴，箱中心为 $(1+3\eta/2)^{1/3}(\sqrt N/P)^{1/3}$ 分别乘 $1/2,1,2$，相对半宽 $\eta/100$，删去 N 的因子。顶层与 $\sqrt N$ 的比值在 $1+\eta$ 与 $1+2\eta$ 之间。每箱素数数目为 $\asymp(\eta/L)(\sqrt N/P)^{1/3}$。相较主稿，选轴时坏前缀比例的界至多额外损失 $\eta^{-3}=X^{o(1)}$。同一面的小轴额外乘子 a 截断至 $\exp(4u)$，按 Euler 权 $a^{-1}\prod_{q\mid a}\lambda_{v_q(a)}$ 归一化，$\log a$ 的期望为 $O(\ell)$，因为每枚素数处的额外指数期望至多 $\sum_{j\ge0}j/q^j$。截断损失 $O(\ell/u)=o(\eta)$，截断内全部选项仍只 $X^{o(1)}$ 个。大轴的重复因子损失 $X^{-1/6+o(1)}$。含三枚大轴的面 D 满足 $\log N/\log(N/D)=2+O(u/L)=2+o(\eta)$。具体地，记 D 的小轴部分为 C。对 $a\mid C^\infty$ 用前缀 $m=Da$，不可见素数 $v$ 只出现一次，$n=Dav$ 的复用权正是 $\prod_{q\mid a}\lambda_{v_q(a)}$，同一标签内各行无重复。因 $\log(N/(Da))\le\log(N/D)$，主稿 (8) 的逐面下界为
$$
 m(D)\ge (1-O(\eta))\frac{H J(D)}{3D}\frac{\log N}{\log(N/D)} .
$$
由 $h(q)\le q$ 与上面 $1/\ell$ 级的正余量，所有含三枚大轴的面均通过门槛。其余非空面缺少至少一枚 $X^{1/6+o(1)}$ 的轴，因而也通过。

主稿第 4 节的普通 Cauchy 计数给
$$
 \mathcal E\gg \frac{H}{2^{\omega(P)}P (L/\eta)^3}.
$$
这里 $\omega(P)=O(u/\ell)$，所以 $\log(H/\mathcal E)\le(1+c+o(1))u$。按容限选取固定 c 即得 (A)。本节证明无需改变小轴集合，也无需下文的加权重叠估计。

## 4　次项探索之一　过渡带积分

以下单列待独立复审的强化式
$$
 \log(H/\mathcal E)=u-\frac{\pi^2}{6}M+o(M).
$$
收敛意义同 (A)，将容差改为 $\varepsilon M$。核心要求是 $\log J$ 门槛上的误差为 $o(\ell^{-3})$，乘 $t$ 后才是 $o(M)$。第二节和第三节分别保证了中心缺失、解析估计、窗口宽度和大乘子截断的这一精度。

**过渡带。** 写 $x=(q/u-1)\ell$。对任意固定 A，在 $|x|\le A$ 上有 $tb_q-\log q=-x+O_A(1/\ell)$，故 $R(q)=\log(1+e^{-|x|})+o(1)$。任意固定 $a<b$ 的过渡带 $a<x\le b$ 包含 $(b-a+o(1))M$ 枚素数，由上述带误差的素数定理直接相减。为给上界，可以把 $R(q)\ge0$ 的求和扩充到全部素数。尾部控制如下。

* $q\le u/2$ 时由 (C) 得 $R(q)\le1/u$。
* $u/2<q\le2u$ 时，由 (C) 得 $R(q)\ll\exp(-|x|/2)$。每个 x 长度为 1 的子区间内至多 $O(M)$ 枚素数，常数在这整段上一致。
* $q>2u$ 时 $R(q)\ll\sqrt u/q$，其总和 $O(\sqrt u\log L)=o(M)$。

先截断再取黎曼和，最后令 A 增大，得到全部余项至多
$$
 (2\int_0^\infty\log(1+e^{-x})\,dx+o(1))M
 =(\pi^2/6+o(1))M.
$$
等式由对数级数逐项积分和交错平方倒数和给出，积分后各项绝对值之和收敛。由 (D)，$t(W_0-T)=O(u/\ell^4)=o(M)$。故 (E) 除以 $D_*$ 后的对数至多 $-u+(\pi^2/6+o(1))M$。将该数目界乘主稿 (5) 中的单标签统一上界 $O(H P(L;N)/\sqrt N)$，并加回异常 d，得到
$$
 \log(H/\mathcal E)\ \ge\ u-(\pi^2/6+o(1))M.                         \tag{F}
$$

## 5　次项探索之二　能量下界所需的许多种小轴集合

**等量交换。** 取固定步长 $h>0$ 和正整数 J。对 $1\le j\le J$，令
$$
 x_j=jh,\quad p_j=\frac1{1+e^{x_j}},\quad r_j=\lfloor hM p_j\rfloor,\quad
 A_0=2h\sum_{j=1}^J x_j p_j+\sigma ,
$$
其中 $\sigma>0$ 固定。以所有不整除 N 的 $q\le u$ 为起点，加入所有不整除 N 的 $u<q\le u(1+A_0/\ell^2)$ 作为公共缓冲。对每个 j，分别在 $-jh<x\le-(j-1)h$ 中任选 $r_j$ 枚旧轴删去，在 $(j-1)h<x\le jh$ 中任选 $r_j$ 枚新轴加入，排除缓冲中的轴，也排除整除 N 的轴。记所有结果的平方自由积组成的集合为 $\mathcal P$。

每个可选小箱仍有 $(h+o(1))M$ 枚素数。实际上 (B) 使 $u/2<q\le u$ 中被 N 排除的素数至多 $O(u/\ell^5)$ 个，另一侧 $u<q\le2u$ 也至多 $O(u/\ell^5)$ 个。缓冲含 $(A_0+o(1))u/\ell^3$ 枚素数，这里再次用带误差的素数定理。固定 h 和 J 后，上述估计保证选取总是可行。

对每个 $P\in\mathcal P$，统一有
$$
 \begin{split}
 \log P &= u+A_0 M+o(M),\\
 \sum_{q\mid P}b_q &\ge T+(\kappa\sigma+o(1))/\ell^3.                 \tag{G}
 \end{split}
$$
第一行因为缓冲的总对数为 $A_0 M+o(M)$，每次等量交换只改动 $O_{h,J}(1/\ell)$ 的对数。第二行中，缓冲增加 $(\kappa A_0+o(1))/\ell^3$。第 j 箱每次交换至多损失
$$
 \frac{\kappa}{u}\left(\frac{2x_j}{\ell}+O_{h,J}(\ell^{-2})\right)
$$
的权重，这是用 (C) 在两端计算倒数之差得到的。乘以 $r_j$ 并由 (D) 即得。

不同的选法给出不同的 P。以 $\mathfrak h(p)=-p\log p-(1-p)\log(1-p)$ 表示二元熵，Stirling 公式给
$$
 \log|\mathcal P|=\left(2h\sum_{j=1}^J\mathfrak h(p_j)+o(1)\right) M.   \tag{H}
$$

**补齐大轴。** 对每个 $P\in\mathcal P$ 选择三个大素数箱，中心为 $V_P=(\sqrt N/P)^{1/3}$ 的固定常数倍再同乘 $(1+3\eta/2)^{1/3}$，例如三个常数取 $1/2,1,2$。每箱删去 N 的因子，相对半宽取 $\eta/100$，任一三轴选择都使
$$
 1+\eta < P q_1q_2q_3/\sqrt N <1+2\eta .
$$
以 $T_P$ 记筛除坏前缀之前的组合数。素数定理与 (G) 给出一致的估计
$$
 T_P\asymp(\eta/L)^3\,\sqrt N/P.
$$
仍在主稿第 4 节的四类尺度。把所有小轴重复乘子 a 截断至 $\exp(4u)$，其归一化对数期望 $O(\ell)$ 保证截断损失 $O(\ell/u)=o(\eta)$，因为每枚素数处的额外指数期望至多 $\sum_{j\ge0}j/q^j$。每个 P 下对所有面与 a 作并集，前缀失效率仍然 $X^{-\delta+o(1)}$，箱宽损失仅 $\eta^{-3}$。对于不含大轴的面，$m\le\exp(O(u))=X^{o(1)}$ 保证没有坏前缀。每个 P 留下至少 $T_P/2$ 个组合。无需跨 P 再取中心例外集，因为第二节的前缀引理已经控制各尺度内的全部坏整数。各自的非空面 D 都有
$$
 m(D)\gg H/D,\qquad m(D)\ge\rho B .
$$
后一项在包含全部大轴时需注意 $\log N/\log(N/D)=2+O(u/L)=2+o(\eta)$，结合 (G)、$h(q)\le q$ 与主稿 (8) 的 $O(\eta)$ 精度得到。其余面缺少幂级大轴，门槛有幂级余量。至此每个组合的所有面都是真实达到频率要求的标签。


## 6　次项探索之三　支付共享面的费用

以 $\mathcal I$ 表示保留组合的集合，每个组合记录 P 和三个大轴。$|\mathcal I|\ge\frac12\sum_{P\in\mathcal P}T_P$。在任一已出现的非空面 D 上，令 $v(D)$ 为含该面的保留组合总数，跨所有 P 计数。每个组合的顶层 $d=Pq_1q_2q_3$ 超预算，对每一组合法权有
$$
 \sum_{1<D\mid d}(-1)^{\omega(D)}f_w(D)=-1.
$$
这里及下文 $1<D\mid d$ 允许 $D=d$。用加权 Cauchy，
$$
 1\le A(d)\sum_{1<D\mid d}\frac{m(D)}{v(D)} f_w(D)^2,\qquad
 A(d)=\sum_{1<D\mid d}\frac{v(D)}{m(D)}.
$$
对组合求和时，第二个和式对每个实际出现的面恰好支付一次 $m(D)f_w(D)^2$，因此关键在于 $A(d)$ 的统一上界。

写 $D=CQ,\ C\mid P,\ Q=\prod_{i\in I}q_i$。其余组合的小轴积 $P'$ 若能包含 D，则 $C\mid P'$，因为所有大轴在 $X^{1/6+o(1)}$ 而小轴均至多 $2u$。各枚已指定的大轴在 $P'$ 的箱中至多有 $3!$ 种指派方式，每个命中的箱至少有 $\gg \eta q_i/L$ 枚素数。即使不剔除坏组合，也有
$$
 v(D)\ll\sum_{\substack{P'\in\mathcal P\\ C\mid P'}} T_{P'}(L/\eta)^{|I|}/Q.
$$
利用 $m(D)\gg H/(CQ)$，代入 $T_{P'}\ll(\eta/L)^3\sqrt N/P'$，对至多八个 I 求和，并对 $C\mid \gcd(P,P')$ 求和，得
$$
 A(d)\ll\frac{\sqrt N}{H}
 \sum_{P'\in\mathcal P}\frac{\sigma_1(\gcd(P,P'))}{P'} .
$$
其中 $\sigma_1$ 是约数和函数。对 $g=\gcd(P,P')$，由平方自由性和 Mertens 公式，
$\sigma_1(g)/g=\prod_{q\mid g}(1+1/q)\ll\ell$。

所有 P 的素因子数相同。若从 P 换到 $P'$ 需要删去 k 枚轴，也必加入 k 枚轴。每枚加入的轴均至少 $u/2$，故 $g/P'\le(2/u)^k$。所有可变化的轴总数 $R=O_{h,J}(M)$。多算所有不受分箱限制的选项，得到
$$
 \sum_{P'\in\mathcal P}\frac{\sigma_1(\gcd(P,P'))}{P'}
 \ll \ell\sum_{k=0}^R\binom Rk^2(2/u)^k
 \le \ell(1+\sqrt{2/u})^{2R}=\exp(o(M)).
$$
最后的不等式把非负数平方和扩充为和的平方。这一步避免了主稿普通 Cauchy 所需的 $2^{\omega(P)}$ 的损耗，其对数有 $u/\ell$ 量级，足以淹没次项。

因此对每组合法权，进而对下确界，
$$
 \mathcal E\ge|\mathcal I|\, \frac H{\sqrt N}\exp(-o(M)).
$$
把 (G)、(H) 及 $T_P$ 的估计代入，$\log(L/\eta)=o(M)$，所以
$$
 \begin{split}
 \log(H/\mathcal E)
 &\le u+\left(A_0-2h\sum_{j=1}^J\mathfrak h(p_j)+o(1)\right)M\\
 &=u+\left(\sigma-2h\sum_{j=1}^J\log(1+e^{-jh})+o(1)\right)M .
 \end{split}
$$
最后一步用 $\mathfrak h(p_j)=x_jp_j+\log(1+e^{-x_j})$。给定任意容限，先取充分小的 $\sigma>0$，再固定 h 足够小、Jh 足够大，使两倍右端点和与 $\pi^2/6$ 之差小于所需容限，最后才令 N 增大。结合 (F) 得第四节的强化式。没有对连续参数族取例外集的并。

首项与探索性次项都依赖主稿 (7) 的解析输入。典型性 (B) 的例外比例尽管趋零，仍可能远大于前缀定理给出的幂次例外比例。这些估计不覆盖每个充分大的合格中心，亦没有给出冻结题的完整证明。

## 7　衔接附注　依照实际中心选择截止点

本节保留全导子输入和主稿第 3 节的 $O_\epsilon(X^{2/3+\epsilon})$ 个例外，但**不要求 (B)**。中心的实际小素数缺失可能影响主项。把全部 $q\nmid N$ 的奇素数按大小升序排好，取最短初段，使其中 $b_q$ 的和至少为 T。记末项 $y_*$，初段积 $P_*$，$\theta_*=\log P_*$。若 $T\le0$，取空段、$P_*=y_*=1$。同样以门槛 $T+\ell^{-4}$ 定义 $y_+,P_+,\theta_+$。则在上述幂次例外之外一致有
$$
 \theta_*-(\pi^2/6+o(1))M
 \ \le\ \log(H/\mathcal E)\ \le\ \theta_*+o(M).
$$
此附注只需第四节的余项上界和第六节的单一 P 加权 Cauchy，不需第五节的等量交换。

**两段素数乘积的对数差。** 设 $y=(1+1/\ell)u$，第三节将缺失素数补全的一侧估计在此给出
$$
 \log P(y;N)-T\ge
 \kappa\log\left(1+\frac{\log(1+1/\ell)}{\ell}\right)+O(\ell^{-5})
 \sim \kappa/\ell^2
$$
其中渐近符号只描述右侧表达式，误差由 (C) 与带任意对数次节省的 Mertens 公式给出。所以 $y_+\le y$。每个新增轴 $b_q\ge\kappa/(2u)$，初段至多增加 $1+2u\ell^{-4}/\kappa$ 枚素数。于是
$$
 0\le\theta_+-\theta_*\ll \ell+u/\ell^3=o(M).
$$
这对 $T\le0$ 也成立。这里 $P(y;N)$ 是频率修正的乘积，$P_*,P_+$ 是素数的乘积。

**能量下界。** 第三节的三枚大轴构造取 $P=P_+$，门槛的对数余量 $\ell^{-4}$ 足以吸收 $O(\eta)$ 的全部误差。第六节只用这一个 P 时，重叠和只有 $\sigma_1(P)/P\ll\ell$，包括 $P=1$ 的情形。因此
$$
 \mathcal E\gg \frac{H}{P_+\ell}(\eta/L)^3,
$$
这就给出右侧。

**能量上界。** 若 $T\le0$，由主稿 (5)、(6) 和第三节的截断 Möbius 响应有 $\mathcal E\ll H P(L;N)$，已经足够。若 $T>0$，对 (E) 取 $t_*=y_*\log y_*/\kappa$，提取 $q\le y_*$ 的 $t_* b_q-\log q$。初段超额不超过最后一枚的 $b_{y_*}$，故这一部分连同前置指数为
$$
 -\theta_*+O(\log y_*+t_*\eta)=-\theta_*+o(M).
$$
对 $q>2y_*$，余项之和至多 $O(\sqrt{y_*}\log L)=o(M)$。若 $y_*\le\sqrt u$，其余每项有常数界，和为 $O(\sqrt u)=o(M)$。若 $y_*>\sqrt u$，第四节对 $q\le2y_*$ 的过渡带上界同样适用，因可把缺失素数的非负余项补回。所有局部公式只需 $y_*\to\infty$。余项之和至多
$$
 (\pi^2/6+o(1))\frac{y_*}{\log^2 y_*}\le(\pi^2/6+o(1))M ,
$$
末步用到 $y_*\le(1+1/\ell)u$ 和 $r/\log^2 r$ 在足够大时递增。由 $\theta_*=O(u)=o(\log X)$，超预算标签的异常贡献仍可忽略。这给出左侧，且并未把所有中心的 $\theta_*$ 置换成统一的 u。

