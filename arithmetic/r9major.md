# 公共下筛的绝对值在粗糙大模数上的一致上界

## 1　陈述

$N$ 为充分大的偶数。令 $P$ 为 $(N/3,2N/3]$ 中素数的个数，$n_p=N-p$，$L=\log N$。取任意充分小的固定 $\kappa>0$，$\eta=\kappa^2,\ Y=N^\eta$，并设
\[
 V_N=\prod_{\substack{\ell\le Y\\\ell\nmid N}}
       \left(1-\frac1{\ell-1}\right),\qquad X=P V_N .
\]
文中 $\ell$ 均表示素数。以下常数为绝对常数，充分大的起点可依赖于 $\kappa$。

**结论。** 存在一个与模数 $m$ 无关的公共下筛
\[
 V^-(n)=\sum_{a\mid n}\lambda_a,\qquad
 |\lambda_a|\le1,\quad a\le N^\kappa,\quad
 a\mid\prod_{\ell\le Y}\ell ,
\]
其中支撑限制只针对非零系数。它在所有正整数上满足
$V^-(n)\le\mathbf1_{(n,\prod_{\ell\le Y}\ell)=1}$。在小素数独立模型中，令 $\ell\mid n$ 的概率为 $g_\ell=1/(\ell-1)$ 若 $\ell\nmid N$，否则为零。有
\[
 (1-\varepsilon_\kappa)V_N\le\mathbb E V^-\le V_N,\qquad
 \varepsilon_\kappa\le\exp[-c\kappa^{-1}\log(1/\kappa)].
\]
对任意平方自由、所有素因子均大于 $Y$、$m\le N^{.76}$ 的整数，同时有
\[
 \boxed{\quad
 \sum_{\substack{N/3<p\le 2N/3\\p\ {\rm prime}\\m\mid n_p}}
          |V^-(n_p)|\ \le\ C\,X/m \ \le\ C\,X/\varphi(m).\quad}
 \tag{1}
\]
若 $(m,N)>1$，则原和为零。因此采用 $g_m=\prod_{\ell\mid m}g_\ell$ 时也有 $CXg_m$ 上界。

## 2　同组的两套上下筛

按区间 $J_i=(Y^{2^{-i-1}},Y^{2^{-i}}]$ 将 $\le Y$ 的素数分组，只取非空组。令
\[
 K=\lfloor1/(8\kappa)\rfloor,\qquad k_i=2(K+i),\qquad
 b_i(u)=\#\{\ell\in J_i:\ell\mid u\},
\]
\[
 U_i(u)=\sum_{j=0}^{k_i}(-1)^j\binom{b_i(u)}j,\qquad
 D_i(u)=\binom{b_i(u)}{k_i+1},\qquad Z_i(u)=\mathbf1_{b_i(u)=0}.
\]
Bonferroni 给出 $0\le Z_i\le U_i\le Z_i+D_i$。设
\[
 U(u)=\prod_i U_i(u),\qquad
 D(u)=\sum_i D_i(u)\prod_{j\ne i}U_j(u),\qquad
 V^-=U-D,\qquad V^+=U+D.
\]
乘积差望远镜展开给出 $0\le U-\prod Z_i\le D$，因此 $V^-$ 为下筛，$|V^-|\le V^+$。$U,V^+,V^-$ 都是整除指示的线性组合，每个系数绝对值至多 1。选择了 $k_i+1$ 个素因子的超限组至多有一个，且由模数唯一定位。任何模数至多为
\[
 Y^{\sum_{i\ge0}(k_i+1)2^{-i}}
 =Y^{4K+6}\le N^\kappa .
\]
注意保留了整除 $N$ 的素数。这样下筛不等式对所有正整数都成立。在模型中，这些素数的整除事件概率为零。

由 Mertens 公式，各组的 $\sum_{\ell\in J_i}1/\ell$ 和 $\sum_{\ell\in J_i}g_\ell$ 同时由一个绝对常数 $M$ 控制。小素数独立模型中，$\mathbb E U_i\ge\prod_{\ell\in J_i}(1-g_\ell)\ge e^{-2M}$，$\mathbb E D_i\le M^{k_i+1}/(k_i+1)!$。各组独立，得 $\mathbb E D/\mathbb E U\le\varepsilon_\kappa$，其中 $\varepsilon_\kappa$ 可取上述形式。结合 $\mathbb E U\ge V_N$ 和点态下筛即得均值结论。

## 3　变量 $r$ 上的双禁类均值

令 $n=mr,\ p=N-mr$，先只在 $\ell\le Y$ 上取 $r$ 的均匀独立剩余类。这里 $(m,\ell)=1$，故 $\ell\mid n$ 和 $\ell\mid p$ 分别是一个剩余类，彼此可以相关。若 $\ell\mid N$，两类重合，否则不同。记
\[
 \rho_\ell=\begin{cases}1&\ell\mid N,\\2&\ell\nmid N,\end{cases}\qquad
 \pi_i=\mathbb E[Z_i(n)Z_i(p)]
       =\prod_{\ell\in J_i}(1-\rho_\ell/\ell).
\]
因为 $2\mid N$，最大禁类比例至多 $2/3$，由 $\sum_{\ell\in J_i}1/\ell\le M$ 得 $\pi_i\ge e^{-6M}$。

置 $h=k_i+1$。对 $u=n$ 或 $p$，均有
\[
 \mathbb E D_i(u)^2
 \le\sum_{j=h}^{2h}4^j\mathbb E\binom{b_i(u)}j
 \le\sum_{j=h}^{2h}\frac{(4M)^j}{j!}
 \le e^{4M}\frac{(4M)^h}{h!}=:\zeta_i^2 .
\]
第一步按两个 $h$ 元子集的并集分组。固定一个 $j$ 元并集，对应的有序对子至多 $4^j$ 个。第二步只用单变量在不同素数上的独立性。

利用 $U_i\le Z_i+D_i$ 和柯西不等式，
\[
 \pi_i\le B_i:=\mathbb E[U_i(n)U_i(p)]
     \le \pi_i+2\zeta_i+\zeta_i^2,\qquad
 0\le C_i:=\mathbb E[D_i(n)U_i(p)]\le\zeta_i+\zeta_i^2 .
\]
于是由各组间的独立性，
\[
 \mathbb E[V^+(n)U(p)]
   =\prod_i B_i\left(1+\sum_i C_i/B_i\right)
   \le C\prod_i\pi_i
   = C V_N\prod_{\ell\le Y}\left(1-\frac1\ell\right).
 \tag{2}
\]
这里的 $C$ 绝对，因为 $\pi_i$ 有绝对正下界且 $\sum_i(\zeta_i+\zeta_i^2)$ 在所有充分大的 $K$ 上有绝对上界。最后的恒等式逐素数验证。这一计算保留了 $\ell=2$ 的重合和 $\ell=3$ 可能禁去两个类的情形。

## 4　大于 $Y$ 的筛和周期误差

取 $z=N^{.001}, Z=N^{.03}$，只对 $Y<\ell\le z$ 且 $\ell\nmid m$ 的素数做第二部分的上筛，记这一集合为 $\mathcal Q$。设
\[
 k_\ell(p)=\frac{1/\ell-\mathbf1_{\ell\mid p}}{1-1/\ell},\qquad
 \mathcal E=\{e:e\le Z,\ e\mid\prod_{\ell\in\mathcal Q}\ell\},\qquad
 G=\sum_{e\in\mathcal E}\frac1{\varphi(e)},\qquad
 B(p)=\frac1G\sum_{e\in\mathcal E}\prod_{\ell\mid e}k_\ell(p).
\]
$G\ge 1$。在素数行上 $U(p)=B(p)=1$。均匀剩余类模型中 $B(p)^2$ 的均值为 $1/G$，因为单素数函数均值零，平方均值 $1/(\ell-1)$。按全部 $1/\varphi(e)$ 权重归一化后的 $\log e$ 期望至多 $\sum_{\ell\le z}\log\ell/\ell\le 2\log z$，故
\[
 G^{-1}\ll\prod_{\ell\in\mathcal Q}(1-1/\ell).
\]
省去 $\ell\mid m$ 至多损失 $1+o(1)$ 倍，因为 $m$ 的所有素因子均大于 $Y$，其个数至多 $.76/\eta$。这一损失对固定 $\kappa$ 和充分大的 $N$ 由绝对常数控制。

对 (1) 左边，以所有使 $p=N-mr$ 落在窗口的整数 $r$ 上的非负和
$\sum_r V^+(mr) U(N-mr) B(N-mr)^2$ 作上界。按中国剩余定理，小素数段 (2) 和大素数段的周期均值相乘，所以主项至多
\[
 C\frac Nm V_N\prod_{\ell\le z}(1-1/\ell)
 \ll \frac{N V_N}{mL}\ll X/m .
\]

余项可逐整除指示控制。把 $B(p)$ 写为 $\sum_{c\in\mathcal E}\beta_c\mathbf1_{c\mid p}$，则
\[
 |\beta_c|\le G^{-1}\frac{c}{\varphi(c)}
    \sum_{\substack{e\in\mathcal E\\c\mid e}}\frac1{\varphi(e/c)}
 \le c/\varphi(c)\le\tau(c).
\]
展开 $V^+,U,B^2$，每个 $a,b,c,d$ 要求 $a\mid mr$ 和 $b,c,d\mid N-mr$。所有模数与 $m$ 互素，故条件无解或恰为模 $[a,b,c,d]$ 的一个剩余类。实际计数与区间长度乘其密度之差为 $O(1)$，包括无解情形。总余项至多
\[
 O\!\left(N^{2\kappa}\Big(\sum_{c\le Z}\tau(c)\Big)^2\right)
      =O(N^{2\kappa+.06}L^2).
\]
对 $0<\kappa\le .001$ 和 $m\le N^{.76}$，该项为 $o(X/m)$，因为 $V_N\gg 1/L$。得 (1)。

本证明只给出下筛绝对值的上界和乘积模型的均值。它没有断言 $V^-$ 在每个整数上非负，也没有把 $V^-$ 的带符号二次型当成正定矩阵。

**Lean 4 范围。** ForceEnvelope.lean 中 lower_product 给出逐组下筛乘积差，envelope 给出下筛绝对值的点态上界，signed_below 证明带符号权乘非负平方后的单向不等式。概率矩、周期余项与渐近估计均为手写论证。

## 5　把粗糙门槛改成与下筛水平同阶

上述证明同时允许以下参数。先固定充分大的绝对常数 $T$，再令
\[
  0<\kappa\le .001,\qquad
  \eta=\kappa/T,\qquad K=\lfloor T/8\rfloor .
\]
此处 $K$ 只表示第 2 节的 Bonferroni 截断初值，与另文中对模数所含素因子个数的限制无关。支撑指数满足
\[
 (4K+6)\eta\le(1/2+6/T)\kappa<\kappa.
\]
从各组的阶乘尾和得到
\[
 1-\exp(-cT\log T)\le \mathbb E V^-/V_N\le1 .
\]
尤其可预先固定 $T$ 使该比值至少为 $3/4$。第 3 节的联合均值估计只用 $K$ 超过某绝对下界。第 4 节只需 $Y<z$，支撑指数不超过 $\kappa$，以及对固定的 $\eta$ 有 $\prod_{\ell\mid m,\,\ell>Y}(1-1/\ell)^{-1}\le2$ 对所有充分大的 $N$ 成立。三者都满足，故 (1) 的常数依旧绝对，充分大起点可依赖于 $T,\kappa$。

这个版本的公共下筛均值相对误差随 $T$ 而变，**不**要求在固定 $T$ 后随 $\kappa\to0$ 继续趋于零。对可控模数的带符号计数保留公共精确标量 $P\mathbb E V^-$ 即可。另行在无符号粗糙行与检验函数的交叉项中使用更宽的分布余量时，可重新选择分组截断参数。
