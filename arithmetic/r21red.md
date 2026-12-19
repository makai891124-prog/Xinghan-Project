# 用低零点给每个中心定出正主项，再检验失败中心的差值

这是一份无条件的纸笔推导，使用经典零点估计、显式公式及指数和估计。它不调用全导子 GRH，也未把冻结题的局部 GRH 当成全导子结论。目标是区分两件事。第一，孤立的坏中心能否仅由低零点或低分母效应造成。第二，在不假定坏中心集中成一段的情况下，它们之间需要多少加法碰撞。

## 1　结论

$N\in[X,1.03X]$ 为偶数，$L=\log X$。取中央窗口 $N/3<p\le 2N/3$ 内的素数 p。补数 $N-p$ 的标签为所有不超过 $N^{1/3}$ 的不同素因子的集合。合法实权 $w_1=1$，只许使用不超过 $\sqrt N$ 的平方自由可见轴乘积。对标签 U 写 $f_U=\sum_{d\mid \prod_{q\in U}q}w_d$，记 $m_j(U)$ 为该标签的平方自由 j 素因子补数的真实行数。定义
$$
 \mathcal E(N)=\inf_w\sum_{U\ne\varnothing}m_3(U)f_U^2,\qquad
 \mathcal L(N)=\sum_{|U|=1}\min(m_2(U),m_3(U)).
$$
后一量是只看单轴标签、区分偶数和奇数枚素因子的最小误判数。允许随机判定也相同。

存在绝对常数 $\sigma>0$，对任意固定 $\varepsilon>0$，X 充分大后，以下结论对任意非空集合
$$
 \mathcal A\subset\{N:\min(\mathcal E(N),\mathcal L(N))<X^{1-\varepsilon}\}
$$
均成立，其中 $B=|\mathcal A|$。
$$
 \boxed{\quad E_2(\mathcal A):=\#\{a-b=c-d:\ a,b,c,d\in\mathcal A\}
                     \ge B^4/X^{1-\sigma}.\quad}                   \tag{1}
$$
无须先指定步长或中心段的密度。故总数至多 $X^{1-\sigma}$，没有重复非零差的子集至多 $\sqrt 2 X^{(1-\sigma)/2}$。固定有限个 $[X',1.03X']$ 覆盖 $[X,2X]$，在点数最多的小段内应用 (1)，可略减 $\sigma$、将 $\varepsilon$ 减半而得到整段版本。

这里的 $\sigma$ 可以很小，未声称例外总数比 [双端筛法](r20proof.md) 的 $.964$ 指数好。区别在于只计纯三因子能量，并同时控制单轴奇偶误判和所有异常子集的加性能量。对单个 N，第 5 节还给出一个只用真实素数和明确零点模型的必要条件。这个条件没有消灭孤点。第 8、9 节将门槛进一步提高到 $c\mathfrak S(N)U(N) X/L^2$，可对标签频数作过滤。$U(N)$ 只在可能的例外导子整除 $24N$ 时才会小于 1。

## 2　取出低零点并控制总量

按次序选定一个充分小的绝对常数 $\delta>0$，再取充分大 X。设
$$
 P=X^\delta,\qquad Q=P^{100},\qquad W=(X/4,2X].
$$
本文所需的零点均按重数计。先把所有导子 $\le Q$ 的本原 Dirichlet 特征包括导子 1 合在一起，取 $|\Im\rho|\le Q$、$\Re\rho>39/40$ 的非平凡零点。设 $\rho=\beta+i\gamma$。前三个外部输入如下。

1. [Page 定理与 Siegel 定理](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/) 给出绝对 $c_0>0$，除至多一个实特征的单实零 $\beta_*$ 外，其余零点有 $1-\beta\ge c_0/\log Q$。若有这个例外，记 $u=\min(1,(1-\beta_*)L)$，否则置 $u=1$。总有 $u\ge X^{-o(1)}$，即对任意固定 $\nu>0$ 最终 $u\ge X^{-\nu}$。这项使用 Siegel 的非有效下界。
2. [Thorner、Zaman 定理 1.2](https://arxiv.org/pdf/2208.11123#page=2) 的两个**全导子求和**估计给出，对 $0<s<1/40$，去掉上项的例外后，$1-\beta<s$ 的数目至多 $C u Q^{C s}$，C 绝对。无例外时用其第一式；有例外时用第二式，因 $(1-\beta_*)\log Q\le u$ 在 $u<1$ 时成立。若 $u=1$ 只需第一式。这里不能将一个固定模数的零点密度界直接求和。
3. 对每个本原特征，使用 [Dirichlet 截断显式公式](https://kskedlaya.org/18.785/errorbounds.pdf#page=4)，以及单位高度内 $O(\log(QX))$ 的标准零点计数。同一高度截断的两端相减，常数项消去。提升至非本原特征只丢失整除新模数的素数幂，合计 $O(L^2)$。所有显式公式中的无穷和均已截断。

对任意预定小常数 $\xi>0$，可先取 $\delta$ 足够小，使
$$
        \sum_{\rho\ne\beta_*}X^{-(1-\beta)/30}\le \xi u^4 .          \tag{2}
$$
这里以及下文若没有例外即不作删除。证明按 $j\le(1-\beta)\log Q<j+1$ 分组，首组下端另用 $c_0$。每组计数至多 $Cu e^{C(j+1)}$，末组若跨过 $1/40$ 可直接用定理在 $39/40$ 处的界。计数为整数，所以也至多 $(Cu e^{C(j+1)})^4$。每个权至多 $\exp(-\max(j,c_0)/(3000\delta))$，逐组相加即得。后文先给与 $\xi$ 无关的正常数，再使 (2) 小于所需余量。

为明确误差，令 $Z_\chi(M)$ 包含给定本原特征在 $\beta>39/40,\ |\gamma|\le M$ 的零点。对 $X^{.04}\le V\le 2X$、$v\asymp V$ 的任意固定比例范围内子区间 J，以及本文用到的模数 $\le P^2$ 的特征 $\chi$，有
$$
 \sum_{n\in J}\Lambda_*(n)\chi(n)
 =\int_J\left(1_{\chi\ {\rm principal}}
       -\sum_{\rho\in Z_{\chi^*}(M)} t^{\rho-1}\right)dt
     +O\!\left((V/M+V^{39/40})L^4\right).                         \tag{3}
$$
$\chi^*$ 为本原来源，$\Lambda_*(n)=1_{n\ {\rm prime}}\log n$。这里只用 $M=P^{10},P^{50}$，取 $\delta<10^{-6}$。对被略去的零点，$|\gamma|\le1$ 时直接估计两端差的积分，避免分母 $\rho$ 过小；更高者按 $O(V^{39/40}/|\gamma|)$ 求和。去掉高次幂及端点均在余项内。若显式公式需避开零点纵坐标，可在 $[M,M+1]$ 内选取高度，再按单位段计数付 $O(V L/M)$。

## 3　外素数的同一个模型

记 $e(t)=\exp(2\pi i t)$，$c_k(n)=\sum^*_{a\bmod k}e(an/k)$。对导子 r 的本原 $\chi$ 置
$$
 U_\chi(n)=\frac r{\varphi(r)}\overline{\chi(n)}
             \sum_{\substack{k\le P\\(k,r)=1}}\frac{\mu(k)}{\varphi(k)}c_k(n).
$$
$\mathbf 1$ 指导子 1 的特征。定义 W 上的模型和余项，W 外均置零，
$$
 M_0(n)=U_{\mathbf 1}(n)
       -\sum_{\substack{r\le P\\\chi\bmod r\ {\rm primitive}}}
          U_\chi(n)\sum_{\rho\in Z_\chi(P^{10})} n^{\rho-1},\qquad
 F(n)=\Lambda_*(n)-M_0(n).
$$
共轭配对使其为实数。由 (2)、$r/\varphi(r)=X^{o(1)}$ 和
$\sum_{k\le P}|c_k(n)|/\varphi(k)\ll \tau(n)L^{O(1)}$（用 $|c_k(n)|\le(k,n)$ 展开公因数），有 $\|F\|_\infty\le X^{o(1)}$。

**频率估计。** 令 $\widehat F(\alpha)=\sum_n F(n)e(n\alpha)$，则
$$
               \|\widehat F\|_\infty\le X^{1-\delta/3}.             \tag{4}
$$
给出证明。每个 $U_\chi$ 在最简频率 $-a/q$ 的系数为零，除非 $q=rk$，其中 $k\le P$ 平方自由且 $(k,r)=1$。因为本原特征的加性 Fourier 展开只在导子 r 的单位频率上非零，与 k 的单位频率相加后分母恰为 $rk$。系数绝对值为 $\sqrt r/(\varphi(r)\varphi(k))\le q^{-1/2}X^{o(1)}$。对 $q\le P$ 且 $r\mid q$，这个系数恰为
$$
                 \frac1{\varphi(q)}
                   \sum_{b\bmod q}^*\overline{\chi(b)} e(ab/q).
$$
这是中国剩余定理与本原 Gauss 和公式。若 $q/r$ 有平方因子或与 r 不互素，右边也为零，可在相应素数幂的提升类上直接求和。

所有出现的最简频率分母至多 $P^2$，间距至少 $P^{-4}$。对给定 $\alpha$，至多一个频率 $a/q$ 距离它不足 $1/(3P^4)$。其余项由几何和及分部求和总计 $O(P^{18+o(1)})$，因为每个特征至多 $P^4$ 项，变差代价 $O(P^{10})$，单项几何和 $O(P^4)$，并按 (2) 求和。对唯一的近频率，可将对应的指数和换为同区间积分，或直接估和。

若 $\|\alpha-a/q\|\le 2P/X,\ q\le P$，在素数上将 $e(an/q)$ 展开为模 q 的乘法特征，系数即上式。按 (3) 取 $M=P^{10}$，对余相位分部求和至多损 $O(P)$，特征数至多 P，故余项 $O((X/P^{10}+X^{39/40})P^2 L^4)$。各模型同频率的离散和与积分之差总共 $O(P^{10}+P)$，仍由 (2) 控制。主项逐个吻合。

其余频率用 [Vaughan 素数指数和界，见 Bhakta 等引理 3.13](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/plms.12520)。取 Dirichlet 逼近分母 $q\le \lfloor X/P\rfloor$、误差至多 $1/q^2$ 及 $2P/(qX)$，则 $q>P$。于是外素数和为
$O((X/\sqrt q+X^{4/5}+\sqrt{Xq})L^{O(1)})$。模型的唯一近频率若分母超过 P，直接用其系数界。否则设频差为 $\theta$，$2P/X<|\theta|<1/(3P^4)$。对相位 $\theta n+\gamma\log n/(2\pi)$，当 $|\gamma|\le P$ 时一阶导数距整数 $\gg P/X$、单调，得 $O(X/P)$。当 $P<|\gamma|\le P^{10}$ 时二阶导数绝对值 $\asymp|\gamma|/X^2$，二阶导数界给 $O(\sqrt{|\gamma|}+X/\sqrt{|\gamma|})$。实幂权用分部求和，最后仍用 (2)。这证明 (4)。

## 4　逐中心的模型正性

令 $d\le X^{.70}$ 为整数，其所有素因子 $>P^2$。$J$ 是 $t\asymp V,\ |J|\asymp V,\ V\ge X^{.30},\ dV\asymp X,\ n=N-dt\in W$ 的区间，长度比例常数固定。对每个 N 和每个这样的 d 有
$$
 \sum_{t\in J}\Lambda_*(t) M_0(N-dt)\gg |J|\mathfrak S(N)u^2,
\quad
 \mathfrak S(N)=2\prod_{p>2}\left(1-\frac1{(p-1)^2}\right)
          \prod_{p>2,\ p\mid N}\frac{p-1}{p-2}.                  \tag{5}
$$

**展开和误差。** 将 $U_{\mathbf 1}$ 视作符号为正、指数 $\rho=1$ 的主项，其他零点各带负号。对外层固定 $\chi,\rho$ 与平方自由 k，先将
$$
 H(t)=\frac r{\varphi(r)}\overline{\chi(N-dt)}
             \frac{\mu(k)c_k(N-dt)}{\varphi(k)}
$$
在模 $rk$ 单位群上展开，$t$ 为素数时自动与该模数互素。来自本原特征 $\psi$（导子 $s\mid rk$）的系数为
$C(\chi,\psi,k)=\mathbb E_{b\bmod rk}^* H(b)\overline{\psi(b)}$；$s\nmid rk$ 置为零。每个系数至多 $X^{o(1)}$。对内素数使用 (3) 的 $M=P^{50}$，以 $(N-dt)^{\rho-1}$ 分部求和，损失至多 $O(P^{10} X^{\beta-1})$。k 至多 P 种，每种至多 $P^2$ 个特征，按 (2) 求和后误差总计
$O(P^{13+o(1)}(V/P^{50}+V^{39/40}))=O(VP^{-20})$。
余下每个 $\chi,\rho,\psi,\rho'$ 的积分为
$\int_J (N-dt)^{\rho-1}t^{\rho'-1}dt$，与 k 无关，符号是两个符号之积，内层也包括导子 1 的正主项。

**绝对值与截断。** 写 $\mathfrak S(N)=\prod_p S_p$，$p\mid N$ 时 $S_p=p/(p-1)$，否则 $S_p=1-1/(p-1)^2$。对固定 $\chi,\psi$，让 k 形式上遍历与 r 互素的所有平方自由数，则
$$
 \sum_k |C(\chi,\psi,k)|\ll\mathfrak S(N),\qquad
 \sum_{k>P}|C(\chi,\psi,k)|\le P^{-1/2}X^{o(1)} .               \tag{6}
$$
第二项只须在主项与可能的实零配对时使用。须注意扩展 k 后允许 $p\mid d$，而原和 k 内没有这种素数。为避免混淆，在扩展系数中按素数独立地把 $p\mid d$ 处的 d **替换为 1**，其他地方保持 d，实际 $k\le P$ 的系数完全不变。由中国剩余定理逐素数核算如下。

* $p\mid r$ 时，绝对值至多 $p/(p-1)$ 乘以单位 b 使 $N-db$ 是单位的比例，恰为 $S_p$。
* $p\nmid rs$ 时，可不取 p，也可取一次，其新增系数为 $a_p=S_p-1$，这是 $-c_p(N-db)/(p-1)$ 的单位平均。$\prod(1+|a_p|)$ 相对于相同素数的 $\prod S_p$ 仅损绝对常数，因 $2\mid N$。
* $p\mid s,\ p\nmid r$ 时，必须 $p\mid k,\ p^2\nmid s$，否则无项。若 $p\mid N$，非主特征平均为零。其余情形只有一个特殊单位余类，局部绝对值为 $p/(p-1)^2\le S_p$。

这给出第一式。再对 $p\mid k$ 各乘 $\sqrt p$，第二类的 $p\nmid N$ 部分仍可绝对求积，$p\mid N$ 部分及第一类各至多 $X^{o(1)}$，第三类的 $p^{3/2}/(p-1)^2$ 从 $p=5$ 起小于 1。故得第二式。

**残存四项。** 凡有一个非例外零点参与，按 (6) 第一式、(2) 以及 $t,N-dt\ge X^{1/4}$，总量至多 $O(\xi u^4 |J|\mathfrak S(N))$。若无例外或例外导子 $r_*>P$，只有两个正主项的配对留下，因为外层主项只能引入内层导子 $s\mid k\le P$。按 (6) 延长 k 后其系数为 $\mathfrak S(N)$。

若 $r_*\le P$，延长 k 后，主项和实零形成的四项之和正好为
$$
 \mathfrak S(N)\int_J
  \mathbb E_{\substack{b\bmod r_*\\ (b,r_*)=(N-db,r_*)=1}}
  \left[(1-\chi_*(N-db)(N-dt)^{\beta_*-1})
        (1-\chi_*(b)t^{\beta_*-1})\right]dt.                     \tag{7}
$$
这里的平均在指定类上归一化，类数非零。确实，在 $p\mid r_*$ 处外层用实特征时已有 $p/(p-1)$ 倍的单位限制和特征值；外层为主项时，对 k 中 p 的取舍求和等于 $1-c_p(N-db)/(p-1)=\frac p{p-1}1_{p\nmid N-db}$。内层取实特征时，即使 $p^a\parallel r_*,\ a>1$，该公式仍成立，因为在仅模 p 的单位限制下高导子特征平均为零，与内层特征不能从平方自由 k 导入完全一致。各素数的归一化因子就是 $S_p$。两个括号逐项至少 $1-\exp(-u/4)\gg u$。取 $\xi$ 足够小，再取 $\delta$，最后由 $u\ge X^{-o(1)}$ 吸收 (6) 的尾项及显式公式误差，得到 (5)。

## 5　单个中心失败的必要条件

取 $\tau=\min(\varepsilon/20,\delta/1000)$。下列五种试验均写作
$$
 T_d(N)=\sum_v\psi_d(v)\Lambda_*(N-dv),
\qquad 0\le\psi_d(v)\le L^3,\quad v\asymp V=X/D,\quad d\asymp D .
$$
每一变量为真素数，$\psi_d$ 为分解中各素数的对数之积。所有区间互不相交的要求只在同一次分解内施加，故每个 v 至多一种指定分解。每一试验的 D 和全部区间只依赖于 X，不随 N 改动。

* 第一种 $d=D=1$，$v=xyt$，其中 $x\in[1,1.005]X^{1/4}$，$y\in[1.40,1.405]X^{1/4}$，$t\in[.34,.345]X^{1/2}$。标签 $\{x,y\}$，但 $xy>\sqrt N$。
* 其余四种 d 为 x 箱或 y 箱内的一个素数，D 为相应区间左端点。每种箱各做两次，第一次 $v$ 为 $[.47,.48]V$ 中的素数，第二次 $v=v_1v_2$，$v_1\in[.60,.605]\sqrt V,\ v_2\in[.80,.805]\sqrt V$。两次标签均为 $\{d\}$，补数分别有两枚、三枚素因子。

直接相乘可知这些补数都在中央窗口。固定除最后一枚外的所有内素数，对最后一枚用 (5)，三个可能前缀是 $xy,d,dv_1$。再以素数定理加总，知每个试验将外素数换作 $M_0$ 后都至少有 $VX^{-o(1)}$ 的权重。

把 $T_d(N)<VX^{-\tau}$ 的试验称为失败。由 (5) 每次失败都要求
$$
 \left|\sum_v\psi_d(v)F(N-dv)\right|\ge VX^{-2\tau}.            \tag{8}
$$
若第一种成功、其余每种失败的 d 都不超过 $DX^{-3\tau}$ 个，删去所有失败的端点。第一种原有至少 $X^{1-\tau}/L^4$ 个不同行，每端点至多关联 $O(V)$ 行，删去共 $O(X^{1-3\tau})$ 行。留下的每个端点有两类单轴行各至少 $VX^{-\tau}/L^3$ 个。故 $\mathcal L(N)\gg X^{1-2\tau}/L^7$。每个留下的双轴行有
$$
 f_{\{x\}}+f_{\{y\}}-f_{\{x,y\}}=1.
$$
三项平方和至少 $1/3$。对这些双轴行求和，单轴平方的重数至多是对应真实三因子单轴行数的 $O(X^\tau L^3)$ 倍，故 $\mathcal E(N)\gg X^{1-2\tau}/L^7$。这与异常条件矛盾。因此每个异常中心至少有一种试验在不少于 $DX^{-3\tau}$ 个 d 上满足 (8)，第一种仅需一个。

## 6　不同质数分母之间的两步路径

取上一节某一种试验，分母集 $\mathcal D$ 是对应的素数箱或 $\{1\}$。令
$$
 T_h^F(\alpha)=\sum_n F(n)F(n+h)e(n\alpha),\qquad
 W_0(h)=|T_h^F(0)|+
      \sum_{d\in\mathcal D}\frac1d\sum_{a=1}^{d-1}|T_h^F(a/d)|.
$$
对 $h=M-N$，由剩余类示性函数的 Fourier 展开及 $\sum_{d\in\mathcal D}1/d\ll1$，有
$$
 \sum_{d\in\mathcal D}\left|\sum_{v\in\mathbb Z}F(N-dv)F(M-dv)\right|
     \ll W_0(h).
$$
关键是
$$
                 \sum_h W_0(h)^2\le X^{3-\delta/10}.             \tag{9}
$$
为证明，先用 Parseval 得
$\sum_h|T_h^F(\alpha)|^2=\int_0^1|\widehat F(\beta)|^2|\widehat F(\beta+\alpha)|^2d\beta$
（F 实值）。$\alpha=0$ 给出 $X^{3-2\delta/3+o(1)}$ 的上界，若 $\mathcal D=\{1\}$ 已足够。

将圆周分成 $K=\lceil X\rceil$ 个等长小格。记
$$
 m_i=X^{-2}\sup_{[i/K,(i+1)/K]}|\widehat F|^2,\quad
 M_1=\sum_i m_i\le X^{o(1)},\qquad
 \rho_0=\max_i m_i\le X^{-2\delta/3}.
$$
总量界由各格均值加变差给出，具体为
$X^2 M_1\le K\|\widehat F\|_2^2+2\|\widehat F\|_2\|\widehat F'\|_2$，再用支撑与 Parseval。

当 $(j-i)/K$ 模 1 距某个 $a/d,\ 1\le a<d$ 至多 $2/K$，令 $E_d(i,j)=1$，其余为零。它是对称的。记 $w_d(i)=\sum_j m_j E_d(i,j)$，
$e_d=\sum_i m_i w_d(i)$。对每对格子和固定 d 只有至多一个 a 可用，故
$$
              \sum_{a=1}^{d-1}\sum_h |T_h^F(a/d)|^2\ll X^3e_d .
$$

**跨分母计数。** 固定端点格 $i,k$，满足 $E_d(i,j)E_{d'}(j,k)=1,\ d\ne d'$ 的有序三元组 $(j,d,d')$ 只有 $O(1)$ 个。因为 $(k-i)/K$ 必在 $a/d+b/d'$ 的 $4/K$ 邻域内，$1\le a<d,\ 1\le b<d'$。质数 d 和 $d'$ 不同，所得分数模 1 的最简分母恰为 $dd'\asymp X^{1/2}$。任意两个不同的这类分数间距 $\gg X^{-1}$，故只有 $O(1)$ 个分数。每个分母的有序分解只有两种，模 $d,d'$ 分别还原分子 a 和 b，各自唯一。然后 j 只有 $O(1)$ 种。相同分母的路径不适用此论证，因此必须先分出每个格子质量最大的颜色。

令 $c(i)$ 使 $w_d(i)$ 最大，$b_i=\sum_{d\ne c(i)}w_d(i)$。有
$$
 b_i^2\le\sum_{d\ne d'} w_d(i)w_{d'}(i),\qquad
 \sum_i m_i b_i^2\ll \rho_0 M_1^2,\qquad
 \sum_i m_i b_i\ll \sqrt{\rho_0 M_1^3}.
$$
第一式由 $\sum_d w_d(i)^2\le w_{c(i)}(i)\sum_d w_d(i)$，第二式展开以 i 为中间格的路径后，对每对端点用上述计数，第三式用 Cauchy。记 $u_d=\sum_{c(i)=d}m_i$，$B_d=\sum_{c(i)\ne d}m_i w_d(i)$。两端均选中 d 的质量至多 $u_d^2$，其余由对称性至多 $2B_d$。因此
$$
 \sum_d\sqrt{e_d}\le M_1+
     \sqrt{2|\mathcal D|\sum_d B_d}
     \ll M_1+\sqrt D\,\rho_0^{1/4}M_1^{3/4}.
$$
对 d 用三角不等式、对 a 用 Cauchy，得
$$
 \left\|\sum_{d\in\mathcal D}d^{-1}\sum_{a=1}^{d-1}|T_h^F(a/d)|\right\|_{\ell^2_h}
 \ll X^{3/2}D^{-1/2}\sum_d\sqrt{e_d}
 \le X^{3/2-\delta/6+o(1)} .
$$
合并零频率项即 (9)。

## 7　异常中心的差值与限度

从 $\mathcal A$ 中选至少 $B/5$ 个中心构成 $\mathcal A'$，令第 5 节失败的试验类型相同。对该类试验的每次失败取符号 $\epsilon_{Nd}=\pm1$ 对齐 (8)，其余置零。由 $VD=X$，
$$
 BX^{1-5\tau}/5
 \le\sum_{d,v}\psi_d(v)\sum_{N\in\mathcal A'}\epsilon_{Nd} F(N-dv).
$$
对 $(d,v)$ 用 Cauchy，$\sum_{d,v}\psi_d(v)^2\ll XL^6$，另一平方和可以非负扩展到所有整数 v。展开再用第 6 节的剩余类界得到
$$
 B^2X^{1-10\tau-o(1)}
 \le\sum_{N,M\in\mathcal A'}W_0(M-N)
 \le (E_2(\mathcal A)X^{3-\delta/10})^{1/2}.
$$
这就证明了 (1)，可取 $\sigma=\delta/20$。

还可把必须碰撞的差值预先列出。固定相应五类中的每一类，令
$\mathcal H=\{h:W_0(h)\ge X^{1-11\tau}\}$，由 (9) 有 $|\mathcal H|\le X^{1-\delta/10+22\tau}$。在上式中删去不属于 $\mathcal H$ 的部分只减去低阶量。为保证余下确有许多**点对**，也可在第 6 节始终使用
$$
 W_1(h)=\min\left(CW_0(h),\ 
   \sup_{b\in\mathbb Z}\sum_{d\in\mathcal D}
     \left|\sum_{n\equiv b\bmod d} F(n)F(n+h)\right|\right)
 \le X^{1+o(1)}
$$
作为剩余类上界，C 取足够大的绝对常数。末式由 $F$ 的点态界与每一剩余类中的点数直接得到。因此 $\mathcal A$ 中至少 $B^2X^{-10\tau-o(1)}$ 个有序对的差落在这五个预定集合的并中。当 $B\ge X^{12\tau}$ 时，可去掉对角线而保留同阶结论。这一步也说明剩余障碍。$h=0$ 的相关本来就大，单个孤立中心仍然可以完全依靠这条对角线满足估计。

## 8　用多组尺度把门槛提升至自然量级乘实零因子

令 $u$ 与第 2 节相同。存在绝对 $c>0$，使 (1) 及第 7 节位移结论对以下更大集合的任意子集仍然成立，第 7 节取 $\tau=\delta/1000$。
$$
  \min(\mathcal E(N),\mathcal L(N))< c\mathfrak S(N)u^2 X/L^2 .       \tag{10}
$$
还允许先把 $m_j(U)$ 中最小素因子 $\le N^{.042}$ 的行删去，对 $U$ 的素数乘积要求 $\le N^{2/3-.000004}$，再把每个 $m_j(U)<N^{1/3}$ 的计数置零。没有例外实零或 $u=1$ 时，这给出无损的常数量级。这里的 $c$ 一经选定就不随 N 变动。

**同一根轴上的两种三因子行。** 先证一个双素数补段的比较。固定素数 d，$d\asymp D$，设 $V=X/D$。令 $b,t$ 在两个互不相交的固定比例区间，尺度分别为 $R,T$，$RT=V$，$R\ge X^{.20}$、$T\ge X^{.30}$，且 $db\le X^{.70}$、$N-dbt\in W$。这里只用 $d>P^2$。有某个正量 $J_d$ **不依赖于 R 和 T**，使
$$
  u^2\ll J_d\ll 1,\qquad
  \sum_{b,t}\Lambda_*(b)\Lambda_*(t)M_0(N-dbt)
       \asymp V\mathfrak S(N)J_d .                                \tag{11}
$$
比例区间取自下文的有限种相对端点，所有比较常数统一。

无例外或 $r_*>P$ 时第 4 节证明已给出 $J_d=1$。其余情形置 $\lambda(-1)=1,\lambda(1)=u$。对模 $r_*$ 的单位 a，置
$$
 A(a)=\mathbb E_{\substack{z\bmod r_*\\(z,r_*)=(N-daz,r_*)=1}}
        \lambda(\chi_*(z))\lambda(\chi_*(N-daz)),
 \qquad
 J_d=\mathbb E_{a\bmod r_*}^* A(a)\lambda(\chi_*(a)).
$$
显然 $u^2\le A(a)\le1$，而非主实特征在单位群上正负各半，故 $J_d\ge u^2/2$。对任意本文所用 $z'\asymp Z,\ X^{.20}\le Z\le 2X$ 与符号 $\omega$，有
$1-\omega(z')^{\beta_*-1}\asymp\lambda(\omega)$。先固定素数 b，在第 4 节中以 $db$ 作前缀，(7) 的积分与 $T\mathfrak S(N) A(b)$ 同阶，误差 $O((\xi u^4+P^{-1/2}X^{o(1)})T\mathfrak S(N))$ 可以逐 b 吸收。再将 A 在单位群展开，系数绝对值至多 1，用 (3) 及 (2) 得
$$
 \sum_{b\in I_R}\Lambda_*(b)A(b)
 =\int_{I_R}\mathbb E_{a\bmod r_*}^* A(a)
                     (1-\chi_*(a)v^{\beta_*-1})\,dv
     +O\!\left(R\xi u^4+P(R/P^{10}+R^{39/40})L^4\right).
$$
这里 $I_R$ 为 b 区间。对模 $r_*$ 的全部特征，每个本原来源至多出现一次，故零点总量不再乘 P。主积分与 $R J_d$ 同阶，余项可吸收，证毕。相比直接将每枚素数都按 u 下界，这里保留了同一 d 的相对尺寸。

**试验箱。** 置 $\kappa=\delta/1000$，从以下两段各取公比 1.02 的几何数列，分别记为 A、B 箱的左端点，数目各 $\asymp L$。
$$
 X^{1/4-\kappa}\le A\le X^{1/4-\kappa/2},
 \qquad X^{1/4+2\kappa}\le B\le X^{1/4+3\kappa}.
$$
这里 A、B 只作尺度，不表示集合大小。对每对箱取
$$
 x\in[1,1.005]A,\quad y\in[1,1.005]B,\quad
 t\in[.47,.48]X/(AB).
$$
这些三因子行的标签是 $\{x,y\}$，$xy>\sqrt N$。分两次读取同一批行，一次固定 $d=x,\ D=A$，另一次固定 $d=y,\ D=B$。两次都是 (11)，b 指另一枚可见素数。对所有 d 箱另测单轴，单隐藏素数取第 5 节范围，双隐藏素数改为
$$
 b\in[1,1.005]R,\quad t\in[.47,.48]V/R,\qquad
 R\in[X^{.35},X^{.36}]
$$
内公比 1.02 的 $\asymp L$ 个左端点。两枚均超过 $N^{1/3}$ 且 b 更小，所有这种单轴试验也满足 (11)。三类试验补数都落在中央窗口，且各自的素数分解唯一。

**用同一份误差控制上、下端。** 每个固定试验仍用第 5 节的 $\psi_d$，把
$\left|\sum_v\psi_d(v) F(N-dv)\right|\ge VX^{-2\tau}$ 称为偏差过大。先假设每个试验箱中偏差过大的轴最多为 $DX^{-3\tau}$ 个。一个轴在任一相应试验中偏差过大就删掉，故每个 D 箱删掉 $O(LDX^{-3\tau})$ 个。所有未删端点，双余素数真行数由 (11) 夹在 $V\mathfrak S(N)J_d/L^3$ 的两个正常数倍之间。单余素数真行数由 (5) 至少是 $V\mathfrak S(N)u^2/L^2$ 的正常数倍。这里用到了 $u\ge X^{-o(1)}$。

每个 D 箱有 $\gg D/L$ 个未删端点。固定 A、B，先在 x 侧对未删端点求和，得到双轴行至少 $\gg X\mathfrak S(N)u^2/L^4$，再删去 y 侧坏端点至多损失 $O(L X^{1-3\tau})$ 行。加总 $\asymp L^2$ 对箱，得到总行数 $\gg X\mathfrak S(N)u^2/L^2$。每个未删端点的双轴行总度数最多 $\ll V\mathfrak S(N)J_d/L^2$，对应真实三因子单轴行总数至少 $\gg V\mathfrak S(N)J_d/L^2$。因此付费时重数之比仅为常数，与实零因子无关。第 5 节的平方和论证遂给出所需能量。又每端两种单轴行各至少 $\gg V\mathfrak S(N)u^2/L^2$，对 $\asymp L$ 个箱求和得到奇偶误判下界。上述单轴计数本已超过 $N^{1/3}$。双轴标签个数至多 $O(X^{1/2+3\kappa})$，次数过滤最多丢失 $O(X^{5/6+3\kappa})$ 行，另两项过滤不触及所选行。

**异常集。** 若成立 (10)，则必有某个试验箱承载超过 $DX^{-3\tau}$ 条偏差过大的轴。试验总数 $O(L^2)$，按最多者选中心子集所损仅为对数。第 6 节两步路径的最简分母现在至多 $O(X^{1/2+6\kappa})$，故分数间距 $\gg X^{-1-12\kappa}$，路径数上界换成 $O(X^{12\kappa})$。相应在 $\sum_i m_i b_i^2$ 中损 $X^{12\kappa}$，在最后的 $\ell^2$ 范数中只损 $X^{3\kappa}$，仍满足 (9)。因此第 7 节原样给出 (1)，位移集取所有试验的并，总大小仍 $\le X^{1-\delta/20}$。


## 9　一次实零损失以及何时无需损失

令
$$
 U(N)=
 \begin{cases}
  u,& \text{存在例外实零，且 }r_*\le P,\ r_*\mid 24N,\\
  1,& \text{其余情形}.
 \end{cases}
$$
第 8 节的 (10) 可进一步改为
$$
         \boxed{\min(\mathcal E(N),\mathcal L(N))
                       < c\mathfrak S(N)U(N)X/L^2.}               \tag{12}
$$
第 8 节所述过滤仍然允许。特别是若有必须保留的损失，该批 N 必属于单个模 $r_*/(r_*,24)$ 的零剩余类。

只须讨论 $r_*\le P$ 且 $u<1$。这时 $1-\beta_*<1/L$，故沿任何这样的 X 趋于无穷时，$r_*$ 也趋于无穷，否则有限多个 L 函数会有零点趋近 1。实本原特征的导子奇部平方自由且 2 部至多为 8。这也可直接由单位群看出，奇素数 p 处模 $p^a$ 到模 p 的核是奇阶群，2 处每个模 8 同余于 1 的单位在模任意更高 2 幂下都是平方。因此 $r_*$ 的最大素因子最终至少为 13。

固定任意 $(D_0,r_*)=1$，在模 $r_*$ 的单位 z 中再限制 $N-D_0z$ 为单位，作均匀平均。令 $C_1=\chi_*(z),\ C_2=\chi_*(N-D_0z)$。由中国剩余定理，两个均值各自绝对值至多 $1/11$。确实，对最大素因子 p，局部为非主二次特征，$p\mid N$ 时均值零，否则从 $p-1$ 个单位删去一个，绝对值为 $1/(p-2)$。因此至少有常数比例使 $C_1=-1$。在这些类上 $\lambda(C_1)\lambda(C_2)\ge u$。

若 $r_*\nmid24N$，则存在 $p\ge5$ 整除 $r_*$ 而不整除 N。此处 $C_1C_2$ 的局部因子是二次特征在 $N/z-D_0$ 的取值，变量遍历除 $-D_0$ 外的全部单位，故 $|\mathbb E C_1 C_2|\le 1/(p-2)\le1/3$。于是
$$
 \Pr(C_1=C_2=-1)
  =\tfrac14(1-\mathbb E C_1-\mathbb E C_2+\mathbb E C_1C_2)
  \ge \tfrac14(1-2/11-1/3)>0 .
$$
合并两种情形，$\mathbb E\lambda(C_1)\lambda(C_2)\gg U(N)$，对 $D_0$ 一致。将此界分别用于 (7) 的前缀及 (11) 中每个 $D_0=da$，得 (5) 中的 $u^2$ 可换成 $U(N)$，且 $J_d\gg U(N)$。对未出现的实零或 $u=1$ 情形，本来就有常数下界。代回第 8 节便得 (12)，无需更改任何频率估计。

## 10　反向检验实零损失

本节只在所有补数素因子 $>N^{.042}$ 的过滤下讨论，记 $H_0=\mathfrak S(N)X/L^2$。设存在上文的实零，$r_*\le P,\ r_*\mid N,\ u<1$。则对每个这样的 N 都有
$$
 \mathcal L(N)\ll uH_0,\qquad
 \chi_*(-1)=-1\ \Longrightarrow\ \mathcal E(N)\ll uH_0.          \tag{13}
$$
这不假定有无穷多个例外。若它们存在，(12) 中的损失在这些情形下确有算术来源。

对真实 j 因子行 $N=p+q_1\cdots q_j$，$j=2,3$，各素数都与 $r_*$ 互素。于是 $\chi_*(p)\prod_i\chi_*(q_i)=\chi_*(-1)$。若右边为 $-1$ 取 $j=3$，否则取 $j=2$，都迫使至少一枚素数的特征值为 $+1$。证明这种 j 的总行数 $\ll uH_0$ 即可，因 $\mathcal L$ 不超过任一层总数，而在 $j=3$ 时取所有非常数列权为零即可上界能量。

**一个非负筛权。** 令 $Z=P^{1/4}$，$\mathcal D_0$ 为 $d\le Z$ 且与 N 互素的平方自由数。置
$$
 h(d)=\prod_{\ell\mid d}(\ell-2),\quad
 G=\sum_{d\in\mathcal D_0}h(d)^{-1}\gg L/\mathfrak S(N),\quad
 y_j=\frac{\mu(j)}{Gh(j)}.
$$
这里 $\ell$ 为素数，$2\mid N$。下界可将 $\sum_{n\le Z}1/n$ 中每个 n 写成仅含 N 的素因子的部分乘以平方数再乘与 N 互素的平方自由数，得到 $\log Z\ll(N/\varphi(N))G$。以反演令 $\sum_{d\in\mathcal D_0:j\mid d}\lambda_d/\varphi(d)=y_j$，则 $\lambda_1=1,\ |\lambda_d|\le\varphi(d)$。令
$$
 W_A(b)=\left(\sum_{d\in\mathcal D_0:\ d\mid N-Ab}\lambda_d\right)^2 ,
$$
其中 A 与所有筛素数互素。若 $N-Ab$ 不含这些素数，则权为 1。在这些筛素数之积的单位群上，其均值为
$$
 \sum_{d,e}\frac{\lambda_d\lambda_e}{\varphi([d,e])}
    =\sum_j h(j)y_j^2=1/G,
$$
等号由 $\varphi((d,e))=\sum_{j\mid(d,e)}h(j)$。非负性保证每个特征展开系数的绝对值都至多 $1/G$。展开平方可知只出现导子 $\le Z^2$、与 N 互素的本原来源，至多 $O(Z^4)$ 个。

**稀少的正号素数。** 对 $X^{.04}\le V\le2X$ 的任意固定比例范围内子区间 I，有
$$
 \sum_{b\in I}\Lambda_*(b)W_A(b)\ll V/G,\qquad
 \sum_{b\in I}\Lambda_*(b)1_{\chi_*(b)=1}W_A(b)\ll uV/G.
$$
确实，取上述单位群展开，再用 (3) 的 $M=P^{10}$。第二式另乘 $(1+\chi_*)/2$，导子互素，故本原来源在两列展开中均不重复，新导子至多 $P Z^2$。非例外零点按 (2) 合计 $O(\xi u^4 V/G)$，截断误差 $O(Z^4(V/P^{10}+V^{39/40})L^4/G)=o(uV/G)$。主特征与例外特征组合的主密度是 $(1-t^{\beta_*-1})/(2G)\ll u/G$，给出第二式。第一式没有例外项。取常数权 1 同理得正号素数对数权不超过 $O(uV)$。

若正号出现在 p，取 $A=1$，$N-p$ 无小素因子，第二式直接给出 $O(uH_0)$ 行。若正号出现在内素数，固定除另一枚内素数 b 以外的全部内素数，乘积记为 A。取 $V=X/A$，使用第一式，因为 $N-Ab=p$ 为大素数，故对每个 A 至多 $O(X/(A G L))$ 行。最后对各固定素数按倒数求和，在 $[N^{.042},N]$ 上每个普通素数变量的倒数和 $O(1)$，正号变量为 $O(u)$，由上述常数权估计按倍增段求和即得。合并有限种选择即 (13)。

## 11　核验范围

[ColorGram.lean](lean/ColorGram.lean) 核验了第 6 节的四个有限不等式。依次为去最大颜色后的混合项、混合路径估计到总质量、同色边与关联边分解、平方根和上界。Lean 4.36.0 实编，四个定理的公理输出均为标准的 propext、Classical.choice、Quot.sound。质因数分解的路径计数、解析数论及其余纸笔步骤没有形式化。本稿没有得出无例外结论。
