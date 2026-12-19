# 靠近四分之一次方的频率与按小素数分组的二次型估计

这份札记提供三个独立于阶数的引理。第一，对一切无界实系数，真实行上的平方平均至多为独立模型平方平均的常数倍，且偏差算子只在极窄的顶层上可能显著。第二，趋于零能量的反例，其独立模型展开的质量不能集中于按较小素数定义的稀有事件。第三，按较小素数的精确命中集分组时，超过临界点的指数损失可任意小。这里只在所列范围内证明，不把上界当作所求下界。

## 1. 共用记号与要比较的矩

沿用 [第十三轮逐中心估计](r13shell.md)。$N$ 充分大且为偶数，$p$ 遍历中央窗口中的素数，$n=N-p$，$\ell(a)=\log a/\log N$，$x_d=1_{d\mid n}$。所有列及其因子均平方自由、与 $N$ 互素。$H=(N/\varphi(N))N/\log^2 N$。固定很小的 $\eta>0$，$Y=N^\eta$，$k=\lceil1/\eta\rceil$。只计 $n$ 无 $\le Y$ 素因子的粗糙行。设
$$
 b=1/4+\eta,\qquad 0<\eta<10^{-5},\qquad
 X=\#\{p\}\prod_{q\le Y,\ q\nmid N}(1-g_q)\asymp H/\eta,
 \quad g_q=1/(q-1),\quad h_q=1/(q-2).
$$
$q$ 表示不整除 $N$ 的素数，按平方自由乘法延拓 $g,h$。在独立模型中，$x_q$ 为参数 $g_q$ 的独立伯努利变量，$x_d=\prod_{q\mid d}x_q$。记
$$
 \chi_t=\prod_{q\mid t}\frac{x_q-g_q}{\sqrt{g_q(1-g_q)}}=
 \sqrt{h_t}\sum_{e\mid t}\mu(t/e)x_e/g_e .
$$
这些函数正交归一。写 $F=\sum_d w_dx_d=\sum_t y_t\chi_t$，$Q=\sum_t|y_t|^2$。这里的 $y_t$ 是归一化坐标，与 r13shell.md 第四节的 $y_t$ 相差因子 $1/\sqrt{h_t}$。

同时考虑有限多个预先给定的 $z\in[\eta,.003]$，$Z=N^z$。小轴为 $Y<q\le Z$，大轴为 $Z<q\le N$。将粗糙行按全部命中的小轴之积 $R$ 分组，要求 $r=\ell(R)\le .003$。全局估计就是 $z=\eta,R=1$。固定一组时其独立模型概率与计数尺度分别为
$$
 \pi_R=h_R\prod_{Y<q\le Z}(1-g_q),\qquad X_R=X\pi_R .
$$
允许 $n$ 带平方因子。对含于大轴的 $m$，令 $C_R(m)$ 为该组命中 $m$ 的行数。统一用到

* 当 $\ell(Rm)\le .76$，$C_R(m)\le C_1 X_R g_m$，$C_1$ 为绝对常数。
* 给定整数 $j\ge1$，当 $\ell(Rm)\le .5-jz$，除去总 $g_{Rm}$ 质量 $o_N(1)$ 的模数后，
$$
 \left|C_R(m)/X_R-g_m\right|\le \theta(j)g_m,\qquad
 \theta(j)\le C_2\exp\{-c_2 j\log(2+j)\}.
 \tag{1}
$$
对 $j\le0$ 取 $\theta(j)=C_1+1$。常数 $C_2$ 可加大，故小正整数 $j$ 也由首条处理。

第一条与 r13shell.md 第二节相同，在 $p=N-Rm u$ 上筛，$q\le Z$ 且 $q\mid R$ 时没有否定条件。删去这些因子的局部乘积修正为 $1+o_N(1)$，因为每个 $q>Y$ 且只有至多 $k$ 个。第二条在 $Rm\mid n$ 的条件下对 $q\le Z,q\nmid RN$ 作同一分组容斥，留出指数 $jz/2$，用 Bombieri–Vinogradov 定理。模型值恰为 $X_Rg_m$。对每个固定 $z$ 把全部 $R$ 加在一起时，每个扩展模数 $Rma$ 的原分解至多有 $2^k$ 种，因为 $m$ 取其 $>Z$ 部分，$R$ 是 $(Y,Z]$ 部分的一个因子，$a$ 由余下部分决定。$2^k$ 只在固定参数后吸收于平均分布余项，绝不乘上 (1) 中的 $\theta(j)$。相对误差大于阈值的例外由加权 Markov 不等式剔除，$X_Rg_m\asymp_z H g_{Rm}$。$z$ 和 $j$ 的总选择数只依赖固定参数。

## 2. 标记、修剪和例外行

在固定 $\eta,z$ 后，允许额外标记任意总 $g$ 质量 $o_N(1)$ 的、粗糙且至多 $N^{.501}$ 的模数，包含上节全部例外及下文备用检验例外。取固定很小的 $\alpha>0$。按素因子数从大到小，若当前标记中 $v$ 的严格倍数质量超过 $\alpha g_v$，就也标记 $v$。因每层新增质量至多是旧质量的 $2^k/\alpha$ 倍，最终标记集 $\mathcal M$ 仍有 $o_N(1)$ 质量，$1$ 未标记。删去命中任何标记的行，计数改记 $C'_R$。称一个模数干净，若其所有因子都未被标记。先只用干净且 $\ell(d)\le b$ 的全局列。

固定 $R$ 后保留大轴列 $d$ 当且仅当 $Rd$ 干净。对这样的 $d$，剩下的 $e$ 取任意大轴列、$\ell(e)\le b$。在单项式矩阵 $(d,e)$ 中，把包含如下两个来源的误差合在一起。

* 若 $R[d,e]$ 已标记，实际命中为零，计模型项 $g_{[d,e]}$。
* 若未标记，计删行损失 $(C_R([d,e])-C'_R([d,e]))/X_R$。

两者相加的绝对行和至多 $C_\eta\alpha g_d$。前者按 $Rd$ 的标记严格倍数计，每个公倍数对应至多 $2^k$ 个 $e$。后者每个 $n$ 命中至多 $2^k$ 个 $e$。对删行原因 $v\in\mathcal M$，若与 $R$ 的小轴状态不兼容，命中为零。若兼容，$v/(v,Rd)$ 只有大轴，且 $[v,Rd]$ 指数至多 $.501+.003+b<.76$。第一节给出损失至多 $C_1g_d g_v/g_{(v,Rd)}$。按 $(v,Rd)$ 分组后用标记闭包即可。

对任一保留大轴多项式 $P=\sum v_d x_d$，r13shell.md 第四节的粗反演界给
$$
 \sum_d g_d v_d^2\le C_\eta\,\mathbb E_0 P^2 .
$$
因此由对称性和 $2|v_dv_e|\le v_d^2+v_e^2$，上述两种损失在正交坐标中合计的算子范数为 $O_\eta(\alpha)$。所有干净列组成的集合向下封闭，大轴正交基变换的每个子列仍被允许。

还需核对修剪不会把重要的模型质量丢掉。将全局干净列 $d$ 写为 $d_s d_l$，分别只含小轴和大轴。$F$ 在给定 $R$ 上的限制为 $F_R$，令 $F'_R$ 是其删除各 $d_s\mid R$ 而 $Rd_l$ 不干净的单项后的多项式。二者在未删的真实行上相等，且
$$
 \sum_{\ell(R)\le .003}\pi_R\|F_R-F'_R\|_0^2\le C_\eta\alpha Q .\tag{2}
$$
事实上对固定 $d$，$d_s\mid R$ 且 $Rd_l$ 不干净的概率至多
$$
 g_{d_s}\sum_{j\mid d}\sum_{\substack{v\in\mathcal M\\ j\mid v,\ j<v}}g_v/g_j
 \le 2^k\alpha g_{d_s}.
$$
将删除项按 $d_l$ 合并。每个 $R$ 只有 $2^k$ 个可能的 $d_s$，对同一 $d_l$ 的系数和用平方和界。不同 $d_l$ 间的独立模型矩阵有 $\sum_e g_{[d_l,e]}\le 2^k g_{d_l}\prod_{q>Y}(1+g_q)\ll_\eta g_{d_l}$，此处乘积只到 $N$。最后再用全局粗反演界即得 (2)。该结论没有要求 $R$ 族之间不重叠，作为不同 $z$ 时的误差可在固定 $z$ 个数之后再选 $\alpha$。

## 3. 正交基中的加权行和

只用 $\ell(u),\ell(v)\le\beta\le b$ 的大轴频率，取
$$
 D=\frac{r+2\beta-.5}{z}.
$$
令 $\mathcal K_R$ 为 $X_R^{-1}\sum_{\text{保留行}}\chi_u\chi_v$ 的矩阵，恒等矩阵为独立模型。对任意固定 $\lambda>0$ 有与 $\eta,z,R$ 无关的常数，使
$$
 \|\mathcal K_R-I\|_{2\to2}\ \le\ C_\eta\alpha+
 \begin{cases}
 C_\lambda\exp(\lambda D),&D\ge0,\\
 C_\lambda\exp(-c|D|\log(2+|D|)),&D<0.
 \end{cases}\tag{3}
$$
此处 $N$ 只须在给定全部参数后充分大。若 $z=\eta,R=1,\beta=b$，则 $D=2$。在全局矩阵里仅保留至少一端满足 $\ell(u)\le b-T\eta$ 的元素，算子范数也至多 $2C_\eta\alpha+C_\lambda\exp(-cT\log(2+T))$，其中 $T\ge 4$。这最后一条是对偏差矩阵而非 $\mathcal K_R$ 本身的断言。

证明如下。第二节的修剪项已另计。其余单项式误差按 (1) 控制，标记项置零。固定 $u,v$，展开正交基，按 $d\mid u,e\mid v$ 取绝对值，有贡献
$$
 \sqrt{h_u h_v}\frac{1}{g_c}
   \theta\left(\left\lfloor\frac{.5-r-\ell(m)}z\right\rfloor\right),
 \quad c=(d,e),\qquad m=[d,e].
$$
分成 $j\le (2\beta-\ell(m))/z<j+1$ 的层，$j=0,1,\ldots$。在第 $j$ 层上 $\theta$ 可用非增上界 $\theta(\lfloor j-D\rfloor)$。令
$$
 a=u/d,\quad b'=v/e,\quad i=d/c,\quad t=e/c,\quad
 u=aic,\quad v=b'tc.
$$
有精确关系
$$
 ab'c=uv/m\le N^{(j+1)z},\qquad
 \beta-(j+1)z<\ell(t)\le\beta . \tag{4}
$$

取 $\gamma=\lambda/2$。对每个大轴素数设 $\delta_q=\exp(-\gamma\ell(q)/z)$、$\Phi(q)=(1+\delta_q)/(1-\delta_q)$，对应乘法延拓 $\Phi$。在加权 Schur 行和中给 $u$ 用权 $P_u=\sqrt{h_u}\Phi(u)$。对每组 $(d,e)$，把该矩元乘 $P_v/P_u$ 后，去掉 $\theta$，等于
$$
 \frac{h_c}{g_c}
 \frac{h_{b'}\Phi(b')\,h_t\Phi(t)}{\Phi(a)\Phi(i)} .
$$
由 (4) 插入不小于 1 的因子 $\exp(\gamma(j+1))\exp(-\gamma\ell(ab'c)/z)$。$h_c/g_c\le 2$ 对充分大 $N$ 一致。略去不必要的互素限制，将 $u$ 的每个素因子分给 $a,i,c$ 的全部权重之和为
$$
 \frac{\delta_q}{\Phi(q)}+\frac{1}{\Phi(q)}+\delta_q=1.
$$
这是不用最大因子个数 $k$ 的关键。$b'$ 部分因 $\sum_{q>Z} h_q\Phi(q)\delta_q=O_\gamma(1)$ 有界。这里和下文可将素数和截到 $N$，再按 $hz<\ell(q)\le(h+1)z$ 取 $h\ge1$ 用 Mertens 公式。也得到
$$
 \sum_t h_t\Phi(t)\le\prod_{q>Z}(1+h_q\Phi(q))\ll_\gamma z^{-1}.
$$

需要一个更窄的余因子和。任意宽度 $(j+1)z$ 的指数区间 $I$ 都满足
$$
 \sum_{\ell(t)\in I,\ t\le N} h_t\Phi(t)\ll_\gamma 1+j . \tag{5}
$$
简单证明取 $B=N^{\sup I}$，$A=N^{\inf I}$，令 $h_t\Phi(t)=t^{-1}\prod_{q\mid t}(1+e_q)$，$e_q=q h_q\Phi(q)-1\ge0$。按 $(1+e_q)$ 展开，固定选出的因子 $f$ 后，其余粗糙乘数 $w$ 落在 $(A/f,B/f]$。若 $w=1$ 费用至多 1。其余 $\sum 1/w\ll 1+\ell(B/A)/z$，由粗糙数上界 $\#\{w\le U:P^-(w)>Z\}\ll U/\log Z$（$U\ge Z$）与分部求和。该上界也可由普通上界筛筛至 $Z^{.01}$、取水平 $Z^{.2}$ 得到。$f$ 的总开销至多 $\prod_{q>Z}(1+e_q/q)=O_\gamma(1)$。这证明 (5)。

因此第 $j$ 层的绝对加权行和及列和均至多
$$
 C_\gamma (1+j)e^{\gamma(j+1)}\theta(\lfloor j-D\rfloor).\tag{6}
$$
对非对称子块也可直接用这同一上界。对 $D\ge0$ 求和，先把 $j\le D+1$ 的层按几何级数相加，再对其余层用 $\theta$ 的超指数衰减，所得 $(1+D)e^{\gamma D}$ 可吸入 $C_\lambda e^{\lambda D}$。对 $D<0$ 直接求和。标准加权 Schur 引理给 (3)。在全局矩阵中，若至少一端低于顶层 $T\eta$，便自动有 $j\ge \lfloor T\rfloor$，总尾如声称，修剪项可按全矩阵减顶层主子块处理。

## 4. 给定小轴后的两个范围

固定 $1/2<\nu<1$，写大轴正交多项式 $F'_R=G_R+J_R$，$G_R$ 只保留 $\ell(u)\le b-\nu r$ 的频率，其余为 $J_R$。在 $r\ge Kz$、$K$ 充分大时有
$$
 X_R^{-1}\sum_{\text{保留行}} G_R^2
 \ge [1-C_\eta\alpha-C_{\lambda,\nu}e^{-c_\nu K\log(2+K)}]\|G_R\|_0^2,\qquad
 X_R^{-1}\sum_{\text{保留行}} J_R^2
 \le (C_\eta\alpha+C_\lambda e^{\lambda r/z})\|J_R\|_0^2 .
 \tag{7}
$$
因为第一项的 $D\le 2-(2\nu-1)K$，第二项的 $D\le 2+r/z$。任取大轴两个支集，若分别要求 $\ell(u)\le b-\nu_1 r$、$\ell(v)\le b-\nu_2 r$ 且 $\nu_1+\nu_2>1$，对应混合矩相对独立模型的误差也按第一项控制，指数常数改用 $\nu_1+\nu_2-1$。证明中将 $2\beta$ 换成两侧的预算和，(4) 里 $\ell(t)$ 的区间上端换成第二侧预算即可。

## 5. 从小活跃能量转为全局近零向量

本节给反集中引理提供一个明确的使用场景。设反例序列满足 $E=o(H)$，并且所有 $d>N^b$、$P^-(d)>Y$、$|w_d|>\epsilon_N$ 的合法列总倒数 $o(1)$，其中 $\epsilon_N\to0$。先把这些列加入标记。全局 $F$ 只取未删且 $\ell(d)\le b$ 的部分，则在保留行上与原响应之差至多 $2^k\epsilon_N$，故 $X^{-1}\sum_{A\ne\varnothing} F^2=o_N(1)$。$w_1=1$ 给 $Q\ge c\eta$，见 r13shell.md 第四节。

用 [r9mixed.md 第四节](r9mixed.md) 的三带检验 $U$。各带取
$$
 [.04485,.04499],\quad [.06785,.06799],\quad [.13732,.13734].
$$
$\ell(q_1q_2q_3)\ge .25002>b$，故 $\mathbb E_0 FU=0$。任意行 $|U|\le C$，空标签 $U=F=1$，且单项式系数绝对值不超过常数。对每个 $d\le N^b$ 及检验单项式 $x_e$，$m=[d,e]$ 乘以仅用 $\le Y$ 素数形成的扩展模数 $a\le N^{.00004}$ 后，可以拆成指数至多
$$
 .25001+.13734+.00004=.38739,\qquad .04499,\qquad .06799
$$
的三个因子。因而可用 [Maynard 定理 1.2](https://arxiv.org/pdf/2006.08250#page=3)，参数及随 $N$ 变化的剩余类见 r9mixed.md 第二节。沿用第一节分组容斥，此处可取组截断参数 $\lfloor .00004/(8\eta)\rfloor$，对充分小的 $\eta$ 筛扩展不超限。除总 $g$ 质量 $o_N(1)$ 的模数以外，未删行的计数误差有
$$
 |C_1(m)/X-g_m|\le \zeta_\eta g_m,\qquad
 \zeta_\eta\le \exp\{-c_3\eta^{-1}\log(1/\eta)\}.
$$
这里下标 1 指 $R=1,z=\eta$。例外模数指数至多 $.50033$，一并按第二节标记。用第二节的单侧修剪估计和 $\sum_e g_{[d,e]}\le 2^k g_d O(1/\eta)$，无需删除检验列，即得
$$
 X^{-1}\left|\sum_{\text{保留行}}FU\right|
 \ll (C_\eta\alpha+2^k\zeta_\eta/\eta)\sum_d g_d|w_d|.
$$
$C_\eta$ 可依赖 $\eta$。粗反演和 Cauchy 给 $\sum_d g_d|w_d|\ll 2^{k/2}\eta^{-1}\sqrt Q$。先令 $\eta$ 充分小再选 $\alpha$，故上述混合矩至多 $\delta Q$，其中 $\delta>0$ 可预先任意指定。非空标签上两种矩的贡献均 $o_N(1)$，空标签上相同，得到
$$
 y^\top\mathcal K_1 y\le \delta Q+o_N(1),\qquad
 \|\mathcal K_1 y\|_2\le C\sqrt\delta\,\|y\|_2\quad(N\text{ 充分大}).\tag{8}
$$
第二式用 (3) 的全局有界性和 $\mathcal K_1$ 半正定。

## 6. 极窄顶层上的反集中

令 $\mathcal E$ 为任意只依赖 $N^{\epsilon_0}<q\le N^\rho$ 的素因子命中的事件，$0<\epsilon_0<\rho<.01$ 固定。写 $\mathbb P_0(\mathcal E)$ 为这些轴在独立伯努利模型中的概率。对任一固定整数 $T\ge 4$，从 (8) 有
$$
 \frac{\sum_{u:\ \ell(u)\le b-T\eta\ \text{或}\ \mathcal E(u)}|y_u|^2}{Q}
 \le C(\delta+e^{-cT\log(2+T)})+
 C_T\left(\mathbb P_0(\mathcal E)+\rho+T\eta+o_N(1)\right)
 +C_\eta\alpha .\tag{9}
$$
这里 $\eta$ 可在 $T,\epsilon_0,\rho$ 之后选足够小，尤其 $2(T+1)\eta<\epsilon_0$。只取第一种低层事件时无需 $C_T$ 那一项。

证明。写 $y=\mathcal K_1 y-(\mathcal K_1-I)y$。低层和第 (6) 式的 $j\ge T$ 尾部已由 (3)、(8) 控制，剩下只需将偏差矩阵限制到事件 $\mathcal E$ 的行或列。考虑列端 $v$ 满足 $\mathcal E$，$j<T$。由 (4) 中 $b'c$ 的指数至多 $T\eta$，故 $t$ 必满足同一事件。固定 $\gamma=1$，(5) 在这里的区间 $I$ 位于 $.20$ 以上且宽至多 $T\eta$。有
$$
 \sum_{\ell(t)\in I,\ \mathcal E(t)}h_t\Phi(t)
 \ll_T \mathbb P_0(\mathcal E)+\rho+T\eta+o_N(1).
 \tag{10}
$$
为证此式，插入 $1\le5\ell(t)=5\sum_{q\mid t}\ell(q)$，令 $w=t/q$。任意宽 $T\eta$ 的指数窗内 $\sum_q\ell(q)h_q\Phi(q)\ll T\eta$，由 Mertens 公式且 $q>Y$。若 $\ell(q)\le\rho$，则 $\ell(w)$ 落在宽至多 $\rho+T\eta$ 的邻窗，(5) 给出 $w$ 的总质量 $O(\rho/\eta+T)$。若 $\ell(q)>\rho$，则 $\mathcal E(w)$ 成立。此时对 $w$ 放宽至全欧拉积，所得质量至多 $C/\eta$ 乘以参数 $h_q\Phi(q)/(1+h_q\Phi(q))$ 的独立模型中的 $\mathcal E$ 概率。与原先 $g_q$ 的总变差至多
$$
 \sum_{\ell(q)\ge\epsilon_0}h_q(\Phi(q)-1)
 \ll \exp(-\epsilon_0/(2\eta))+o_N(1).
$$
再要求 $\eta$ 足够小使该项 $\ll\eta+o_N(1)$，即得 (10)。

因此限制列端的绝对加权行和按 (10) 受控，列和仍由 (6) 有界。对该矩阵用加权 Schur 得其算子范数的平方满足 (9) 所需界。转置处理限制行端。用三角不等式即得 (9)。这里的结论是一个高频反集中估计，并没有把 $|y_u|^2/Q$ 与模型乘积概率逐点等同。

## 7. 参数与边界

(9) 可用于下列顺序。先指定允许的向量误差，再选整数 $T$ 使尾项很小，随后指定足够小的 $\rho$。可在 $(0,\rho]$ 内预选任意有限组互不交叠的对数素数带，先将相应独立模型下的坏事件概率压低，再选 $\eta$ 远小于最小带端。最后选闭包阈值 $\alpha$ 和充分大 $N$。全套引理对原系数无大小与阶数约束，但 (8) 仍以长列的显著倒数质量趋于零为前提。把 (7) 和 (9) 连接成下界还需处理不同被观察频段之间的抵消，不能因为某一类稀有事件在独立模型中概率小就直接删去相应真实行。

