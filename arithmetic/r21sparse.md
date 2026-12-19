# 真实窗口中带符号筛权的精确费用曲线

## 1　两种可比的限制

固定充分大的偶数 N，不需要任何 GRH。记 $L=\log N$，$p$ 遍历 $N/3<p\le2N/3$ 中的素数，$n=N-p$，P 为行数。$X_0=\int_{N/3}^{2N/3}du/\log u\sim P$。标签 $A_p$ 为 $n$ 中不超过 $N^{1/3}$ 的不同素数之积。实筛权满足 $w_1=1$，支撑在平方自由、素因子不超过 $N^{1/3}$、$d\le\sqrt N$ 的列上。写
$$
 F_w(p)=\sum_{d\mid A_p}w_d,\quad E(w)=\sum_{p:A_p>1}F_w(p)^2,
 \quad\mathcal C(w)=\sum_{d>1}\min(1,|w_d|)\log d .
$$
本轮将**两种符号**都计费。某个系数即使任意大，费用仍只算一次。上一轮仅对负系数计费的下界继续有效，本篇的精确等价没有用于仅收负权的情形。

取 $A=A(N)\to\infty,\ \log A=o(L)$。记
$$
 E_{\rm sum}(N,A)=\inf_{\mathcal C(w)\le A}E(w),\qquad
 E_{\rm cut}(N,A)=\inf_{w_d=0\ (d>A)}E(w).
$$
下文素数变量不整除 N，故均为奇素数。$g_q=1/(q-1)$，$h_q=g_q/(1-g_q)=1/(q-2)$，延拓至平方自由互素数上的乘性函数。写
$$
 V_N(t)=\prod_{q\le t}(1-g_q),\qquad
 G_N(t)=\sum_{\substack{d\le t,\ (d,N)=1\\ \mu^2(d)=1}}h_d .
$$
**纸笔定理。** 对每个这样的序列，包括按 N 任意选择预算的情形，一致有
$$
 E_{\rm sum}(N,A)\sim E_{\rm cut}(N,A)\sim P/G_N(A).                 \tag{1}
$$
甚至将 $\mathcal C$ 替换为完整的非零列对数和、$\sum |w_d|\log d$，或仅限制非常数非零列数不超过 A，结论也一样。系数可只取有理数。前两种替换由同一上界和原下界直接得到，列数版见下文第 6 节。

这里的精确常数依赖 N 的素因子。除非另给条件，不应随手将 $G_N(A)$ 换成仅含 $\varphi(N)/N$ 的倍数。与仅使用实际读位的预算之间的精确比值见[比值稿](r21ratio.md)。

本定理还有一个适用于**所有支撑**的下界。只需在某个趋向无穷的 $T=N^{o(1)}$ 上满足
$$
 B_T(w)=\sum_{\substack{d>T\\(d,N)=1}}\frac{\min(1,|w_d|)}{\varphi(d)}
          =o(1/G_N(T)),
$$
就有
$$
 E(w)\ \ge (1-o(1))P/G_N(T).                                         \tag{2}
$$
费用条件不限制 $d\le T$ 的权重和数目。特别地，若出现题面的低能量见证，其余下的列在每一这样的尺度上都必须有不可忽略的总命中质量。这没有消去 $\sqrt N$ 附近的任意系数。

## 2　实际使用的初等界

省略 N 下标。对于任何 $t\ge3$，有
$$
 G(t)\le V(t)^{-1}\ll\log t,\qquad G(t)V(t)\gg1 .                  \tag{3}
$$
第一式由欧拉积，第二式可由[比值稿第 2 节](r21ratio.md)中无删素数的卷积证明并用单调性，独立于本定理。以下也给一个不需精确常数的论证。独立地让各 $q\le t$ 以概率 $g_q$ 出现，$G(t)V(t)$ 等于其乘积不超过 t 的概率。要求 $q>t^{1/4}$ 全不出现的概率有正下界，前段总对数的均值至多 $(\log t)/4+O(1)$，故 Markov 足够。

对任意素数子集上构成的 $G'$，有
$$
 G'(b)-G'(a)\ \le\ G'(b)\,\frac{\log(b/a)+O(1)}{\log a}\qquad(1<a\le b).  \tag{4}
$$
对该带内每项先乘 $\log d/\log a\ge1$，拆 $d=mq$ 及 $\log d=\sum_{q\mid d}\log q$，在固定 m 后对 $a/m<q\le b/m$ 的 $h_q\log q$ 求和。由[移植的梅滕斯估计](lean/ElementaryMertens.lean)和[区间引理](lean/BandMass.lean)，放宽到全部奇素数后上界为 $\log(b/a)+O(1)$，因为 $\sum_{q>2}\log q/(q(q-2))$ 收敛。下端小于 1 时用 1 替代。

对空标签数 Z，用线性上筛至 $N^{1/3}$，水平 $N^{1/2}/L^C$，得到 $Z\ll P V(N^{1/3})$。在 $T=N^{o(1)}$ 时
$$
 V(N^{1/3})/V(T)\ll\log(\max(L,T))/L=o(1)
$$
由 Mertens 乘积和 $\sum_{q\mid N, q>L} 1/q\ll1/\log L$。从全窗口平方和删去 Z 的代价相对 $P/G(T)$ 可忽略。

## 3　只在有完整子集的观测上重建

以下有限引理是从稀少缺失过渡到任意大系数的关键。取有限轴集 U，独立包含概率 $0<g_q\le1/2$，记 $\pi(S)=h_S/Z_0$，$h_S=\prod_{q\in S}h_q$，$Z_0=\prod_{q\in U}(1+h_q)$。设 $\sum h_q\le M$，可写入的列组成下闭族 $\mathcal D$，含空集，列大小至多 k。记 $G_*=\sum_{d\in\mathcal D}h_d$。令 $f(S)=\sum_{d\in\mathcal D,\ d\subseteq S}w_d$，$w_\emptyset=1$。

若好样本族 $\mathcal O$ 满足 $\pi(\mathcal O^c)=\delta\to0$，固定 M、k 时，不论各系数大小，都有
$$ \sum_{S\in\mathcal O}\pi(S)f(S)^2\ \ge\ (1-o(1))/G_* .             \tag{5} $$
对比简单删行时的困难，坏点上 $f^2$ 可能任意大，不能直接扣除。

令 $\mathcal R=\{S:\forall T\subseteq S,\ T\in\mathcal O\}$。固定 T 的所有超集的总质量至多 $e^M\pi(T)$，故 $\pi(\mathcal R^c)\le e^M\delta$。因 $\pi(\emptyset)\ge e^{-M}$，最终空集保留。只保留 $\mathcal D\cap\mathcal R$ 中的系数，所得新多项式为 H。它在 $\mathcal R$ 上恰等于 f，记这部分的平方质量为 J。在保留列 d 上反演给
$$
 w_d=\sum_{T\subseteq d}(-1)^{|d|-|T|} f(T),\qquad
 \sum_{d\in\mathcal D\cap\mathcal R} h_d w_d^2 \le 2^k e^{2M}J.     \tag{6}
$$
确实，先用 Cauchy 付至多 $2^k$，再按 T 求超集和。展开全模型中的 $H^2$，对每个 d 有
$$
 \sum_{e\in\mathcal D}g_{d\cup e}\le g_d\,2^k\prod_{q\in U}(1+g_q)
 \le h_d\,2^ke^M.
$$
对两系数的积用 $2|uv|\le u^2+v^2$，得 $\mathbb E_\pi H^2\le 4^k e^{3M}J$。

定义 $\psi_q(S)$ 在命中时为 $-1$，未命中时为 $h_q$，并令 $K(S)=\sum_{d\in\mathcal D}\prod_{q\in d}\psi_q(S)$。不同乘积相互正交，平方范数为 $h_d$。$H$ 在它们的张成中，因为 $1_{q\in S}=(h_q-\psi_q)/(1+h_q)$，且列族下闭。各乘积在空点的值正好等于其平方范数，故
$$
 1=H(\emptyset)=\mathbb E_\pi HK,\quad
 \mathbb E_\pi K^2=G_*,\qquad |K(S)|\le e^M 2^{|S|}.
$$
因 $\mathbb E_\pi 16^{|S|}\le e^{15M}$，坏点对 K 的平方质量至多 $e^{10M}\sqrt\delta$。分别在两部分用 Cauchy，
$$ 1\le \sqrt{JG_*}+2^k e^{13M/2}\delta^{1/4}\sqrt J .               \tag{7} $$
这证明 (5)，并给一个显式误差。这里的 G 由整个允许列族定义，无须根据未知权重去掉任何极端系数。

## 4　在真实行上生成模型所需的观测

固定 $0<\eta<1/16$，置 $Y=T^\eta$。取所有 $n$ 不被 $q\le Y$ 整除的真行。令 $U$ 为 $Y<q\le T$ 的素数，仍要求 $q\nmid N$。每行的精确模式 $S\subset U$ 指它在 U 内全部命中的轴。小于 Y 的轴已经全部避开，大于 T 的轴暂不限制。令 $C(S)$ 计这些行，$P_Y=P V(Y)$。在该 U 上 $\sum h_q\le\log(1/\eta)+O(1)$。有
$$ \sum_{S\subseteq U}\left|C(S)/P_Y-\pi(S)\right|=o_{N,\eta}(1).     \tag{8} $$
这里只取固定 $\eta$ 后令 N 趋于无穷。

证明时先取任意固定整数 b。给定 $|S|\le b$，置 $d=\prod_{q\in S}q\le T^b$。在 $d\mid n$ 的行中用一维筛避开全部 $q\le T,\ q\nmid Nd$。允许已指定素数以高次幂命中。筛的局部比例 $1/(q-1)$，删除整除 $Nd$ 的素数只减小维数一的逆乘积上界，可统一使用 [Suzuki 定理 14.8](https://www.suzuyu1729.com/notes/NagoyaSeminar2022/RosserIwaniec.pdf#page=98)。取任意固定大参数 s，筛限 $T+1/2$，若遇邻近素数就用 $\lfloor T\rfloor+1/2$，水平为该筛限的 s 次方。主项
$$ Pg_d\prod_{\substack{q\le T\\ q\nmid Nd}}(1-g_q)
     =P V(T)h_d=P_Y\pi(S). $$
上下界相对误差取决于 s，在固定 s 令 N 趋于无穷后再令 s 趋于无穷即趋零。

计数余项对 $m=dv$ 求和，$m\le T^b(T+1)^s=N^{o(1)}$。**此处同一 m 可以有不同指定部分 d**。按 $\tau(m)$ 加权后，用 Cauchy 与 [Bombieri–Vinogradov](https://arxiv.org/pdf/2006.07088#page=1) 处理。具体地，$R(m)=\#\{p:m\mid n\}-P/\varphi(m)$，只计互素平方自由模数，有
$$
 \Big(\sum_{m\le N^{.4}}3^{\omega(m)}|R(m)|\Big)^2
 \le \Big(\sum |R(m)|\Big)\Big(\sum9^{\omega(m)}|R(m)|\Big)\ll_j
 \frac{N}{L^j}\,NL^{11}.
$$
后项用 $|R(m)|\ll NL/m$ 及 $\prod_{q\le N}(1+9/q)\ll L^9$。把对数积分换成 P 的损失有任意固定的对数节省。取 j 足够大即为 $o(P_Y^2)$。这证明 (8) 在 $|S|\le b$ 上成立。同样对没有指定素数、只筛至 Y 的情形得到 $\sum C(S)=(1+o(1))P_Y$。模型中 $\pi(|S|>b)\le M/b$，真实尾部也至多这个数加 $o(1)$。最后令 b 趋于无穷即得 (8)。没有将任意多素因子的模数展开至超过 BV 的范围。

## 5　从观测下界到任意系数

在这些粗糙行上，价格不超过 T 的列只可能来自
$$ \mathcal D=\{D\subseteq U:\prod_{q\in D}q\le T\},\qquad
 k=\lfloor1/\eta\rfloor,\quad G_*=G_{\rm rough}(T)=\sum_{D\in\mathcal D}h_D . $$
先控制比这些更长的列。因合法 $d\le\sqrt N$，普通 [Brun–Titchmarsh 上界](https://kskedlaya.org/18.785/largesieve2.pdf) 给 $\#\{p:d\mid n\}\ll P/\varphi(d)$，对所有互素 d 一致。也可直接在 $p=N-dm$ 上对 m 使用一维上筛。故
$$
 \sum_p \sum_{\substack{d>T\\d\mid A_p}}\min(1,|w_d|)
       \ll P B_T(w)=o(P_Y) .
$$
这里用 (3) 及 $V(Y)\ge V(T)$。取趋零的 $\epsilon$ 足够缓慢，使得删去内和超过 $\epsilon$ 的行只损失 $o(P_Y)$。其余行每项都小于 1，故未截断的长列总扰动绝对值也至多 $\epsilon$。

设留下的 $C'(S)$ 满足 $C'(S)\ge(1-\epsilon')P_Y\pi(S)$ 的模式为好模式，其中另取 $\epsilon'\to0$ 足够慢。由 (8) 可令坏模式总概率趋零。第 3 节应用于 $f$ 为短列读数的情形。反三角不等式表明
$$
 \left(\sum_p F_w(p)^2/P_Y\right)^{1/2}
 \ \ge\ \sqrt{(1-\epsilon')\sum_{S\in\mathcal O}\pi(S) f(S)^2}
          -\epsilon\sqrt{\sum C'(S)/P_Y}
 \ \ge\ (1-o_{N,\eta}(1))/\sqrt{G_*}.
$$
$G_*$ 对固定 $\eta$ 有一致上界，故最后一步允许相对误差。所有空标签行的能量总和仅为 Z。

还须比较 $\frac{V(Y)}{G_*}$ 与 $1/G(T)$，不能把“未命中小素数”视为没有费用。由独立小素数模型，其乘积的对数均值为 $\sum_{q\le Y}g_q\log q\le\log Y+O(1)$。故不超过 $T^{\sqrt\eta}$ 的小轴乘积贡献至少 $(1-O(\sqrt\eta)-o_{N,\eta}(1))/V(Y)$ 的 h 和。把这些乘积与不超过 $T^{1-\sqrt\eta}$ 的粗糙列拼接，因唯一分解没有重复。由 (4) 得
$$
 G(T)\ \ge\big(1-O(\sqrt\eta)-o_{N,\eta}(1)\big)\,G_*/V(Y).
$$
固定 $\eta$ 令 N 趋于无穷，再令 $\eta$ 趋于零，得 (2)。

## 6　尖锐上界、形状稳定性和代价的反向判据

总价限制取 $T=A(\log A)^4$。由于 $d/\varphi(d)\ll\log(2d)$，有 $B_T\ll A/T=o(1/G(T))$。仅限列数 A 时改为 $B_T\ll A\log(2T)/T$ 仍足够，使用 $\log(2d)/d$ 的单调性。支撑列价上限 A 时直接取 $T=A$。式 (4) 给出所有这些 $G(T)\sim G(A)$。

上界取 $z=A/(2\log A)$，用[上一轮第 5 节的 Selberg 权](r20price.md)。
$$
 \lambda_d=\mu(d)\,\frac{\prod_{q\mid d}(1+h_q)}{G(z)}
          \sum_{r\le z/d,\ (r,d)=1}h_r .
$$
这里 d、r 都只取平方自由且与 N 互素的整数，$d\le z$，其余权为零。$\lambda_1=1$ 且 $|\lambda_d|\le1$，故所有费用都满足。展开平方，用 $1/g_k=\sum_{r\mid k}1/h_r$ 和 Möbius 反演得主项 $P/G(z)$。实际平方和的误差由第 4 节带 $3^{\omega(m)}$ 的绝对余项估计控制。式 (4) 给 $G(z)\sim G(A)$，故得到 (1)。

**稳定性。** 如果同一 A 下两组权分别满足上述任一预算，且能量均至多 $(1+o(1))P/G(A)$，则
$$ \sum_{p:A_p>1}|F_w(p)-F_v(p)|^2=o(P/G(A)).                       \tag{9} $$
事实上对相同 T，两组权都满足 (2) 的尾条件。截断绝对值对中点满足次可加性，因此中点也满足。由平行四边形恒等式即得。特别地，所有近最优解在实际读数上都接近上述显式 Selberg 权。不推出每个系数都接近，因为未命中列可以完全不可见。

**全支撑的反向判据。** 若有任何序列 $E(w)=o(P/G(T))$，则沿该序列 $\liminf G(T)B_T(w)>0$，否则可取违反 (2) 的子列。此处还有更细的版本，可把 $B_T$ 换成只计 $P^-(d)>T^\eta$ 的列并使常数依赖任意固定 $\eta\in(0,1/16)$，理由是在第 5 节粗糙行上其余列无命中，且 $V(Y)/G_*$ 对固定 $\eta$ 至少是常数乘 $1/G(T)$。结论迫使代价出现在避开全部小因子的列中。尚未证明这样的列不能同时抵消。

## 7　核验界限

[PriceRepair](lean/PriceRepair.lean) 检验差分反演、丢失后继模式的成本和系数恢复。[FibreKernel](lean/FibreKernel.lean) 以乘积展开证明正交、平方范数和对空点的再现。[RecoveryBound](lean/RecoveryBound.lean) 给出第 3 节用到的加权 Cauchy 和相对误差不等式，以及第 6 节的中点步骤。筛法、删行选择及各重极限依然是纸笔证明。用到的求和输入和来源见[来源说明](r21transfer.md)。

