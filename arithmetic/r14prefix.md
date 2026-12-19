# 无粗糙性限制的两个前缀区间与精确窗口常数

本稿是 [r14red.md](r14red.md) 的独立加强，重点是固定中心时允许前缀 \(m\) 含所有小素数、重复素因子，以及同时对所有前缀控制真实窗口的常数。使用全导子临界线输入 \(\mathcal G\)，其外部范围见 [OpenAI 第 384 项](https://github.com/openai/math/blob/main/lean/docs/384.md)。这不是冻结题只对 \(d\mid N\) 给出的局部条件。以下解析链为纸笔推导。

## 1　定理

令 \(X\le N\le2X,\ N\) 偶，\(L=\log X\)。写
\[
 S_N=2\prod_{p>2}\left(1-\frac1{(p-1)^2}\right)
                    \prod_{2<p\mid N}\frac{p-1}{p-2},
 \qquad S_N(m)=S_N\prod_{p\mid m}\frac{p-1}{p-2}
\]
（第二式只在 \((m,N)=1\) 时使用）。取任意固定 \(\varepsilon>0\)、\(0<\rho<1\)。令
\[
   \tau=\min(\varepsilon,.01)/100,\qquad c=\tau/4,\quad\delta=\tau/10.
\]
定义
\[
    R_N(m)=\#\{v\text{ 素数}:N/3\le mv\le2N/3,\ N-mv\text{ 素数}\}.
\]
在 \(\mathcal G\) 下，除至多 \(O_{\varepsilon,\rho}(X^{9/16+\varepsilon})\) 个中心外，对每个区间 \([D,2D]\)，其中 \(\log_X D\) 属于
\[
            [1/4-c,1/4+c]\ \ \text{或}\ \ [1/2-c,1/2+c],
\]
该区间内至多 \(D X^{-\delta}\) 个与 \(N\) 互素的正整数 \(m\) 不满足
\[
 \boxed{\displaystyle
 \left|\frac{R_N(m)}
 {S_N(m) N/(3m\log N\log(N/m))}-1\right|\le \rho.}                   \tag{1}
\]
同一中心例外集用于所有 \(D\)。仅对第二段时可将例外指数单独改为 \(1/2+\varepsilon\)。式 (1) 允许另外挑选依赖 \(N\) 的前缀子集，但坏点上限仍按完整区间长度计算，不能自动相对化到极稀疏子集。

## 2　冻结区间和光滑上下界

先把 \(m\) 的范围扩到两段各自的指数半宽 \(2c\)，这样原来上端乘 2 的有限因子可吸收。给定很小的常数 \(h>0\)，可取 \(h=10^{-5}\rho\)。将 \(N\) 和 \(m\) 都划成比例至多 \(1+h\) 的箱。共 \(O_\rho(L)\) 组。对当前组取 \(N_0\le N\le(1+h)N_0,\ D\le m\le(1+h)D,\ Y=X/D\)，以下 \(D\) 是当前箱的左端，令 \(\lambda=\log_X D\)。构造两个固定光滑权 \(w_-,w_+\) 包住 \([N/(3mY),2N/(3mY)]\) 的指示函数。

具体地，\(r=N/(mY)\) 介于 \(r_-=N_0/((1+h)X)\) 与 \(r_+=(1+h)N_0/X\) 之间。下权为 \([r_+/3+h,2r_-/3-h]\) 的指示函数与支撑在 \([-h/2,h/2]\) 的非负、积分为一的光滑核卷积，上权将该区间替换成 \([r_-/3-h,2r_+/3+h]\)。两者积分各为 \(r/3+O(10h)\)，导数控制仅依赖 \(\rho\)。无论窗口端点是否为整数，两权均直接给出上下界。

令 \(\Phi\) 光滑、紧支撑于 \((.2,1.6)\)，在 \([.28,1.45]\) 上等于 1，故每个被计的 \(v\) 都有 \(\Phi((N-mv)/X)=1\)。设
\[
 P(\alpha)=\sum_p (\log p)\Phi(p/X)e(p\alpha),\quad
 Z(\theta)=\sum_v(\log v)w(v/Y)e(v\theta),\quad e(z)=e^{2\pi iz},
\]
两和只取素数，\(w=w_\pm\)。定理只需证明对两者有
\[
 \int_{\mathbb T} P(\alpha) Z(m\alpha)e(-N\alpha)d\alpha
         = S_N(m)Y\left(\int w+O(\rho/100)\right),                   \tag{2}
\]
其中加性误差绝对值可取 \(\le\rho/100\)。确实，对所有实际窗口内的 \(v\)，
\(\log v=\log (N/m)+O(1),\ \log(N-mv)=\log N+O(1)\)。由上下包络和 \(r\ge1/(1+h)\)，除去对数权的误差 \(O(1/L)\) 可吸收，得 (1)。

## 3　把前缀的小因子完整纳入主项

用 \(Q=X^{1/2-2\tau}\)。在既约 \(a/q,\ q\le Q,\ |\beta|\le 2Q/(qX)\) 上取
\[
 P_0(a/q+\beta)=X\frac{\mu(q)}{\varphi(q)}F_\Phi(X\beta),\qquad
 F_\Phi(s)=\int\Phi(t)e(st)\,dt ,
\]
其余取零。弧互不重叠。对所有箱，\(v\asymp Y\gg Q X^\tau\)，因此 \(v\) 与模数互素。把 (2) 中 \(P\) 换成 \(P_0\)，展开得到
\[
 \sum_{q\le Q}\frac{\mu(q)}{\varphi(q)}
 \sum_v (\log v)w(v/Y)c_q(N-mv)
 \int_{|s|\le 2Q/q}F_\Phi(s)e((mv-N)s/X)\,ds ,                     \tag{3}
\]
其中 \(c_q\) 是 Ramanujan 和。没有主模数粗糙性假设。对每个有贡献的平方自由 \(q\)，写
\[
 q=gk,\quad g\mid\operatorname{rad}(m),\quad(k,m)=1 .
\]
若 \((m,N)=1\)，则 \(c_g(N-mv)=\mu(g)\)，两次符号相消，留下 \(1/\varphi(g)\)。在模 \(k\) 单位群上对 \(c_k(N-x)\) 作乘法特征展开，取 \(x=mv\)。主特征均值为 \(\mu(k)c_k(N)/\varphi(k)\)。若去掉截断且积分扩到实线，傅里叶反演给出 1，所得奇异级数即
\[
  \sum_{g\mid\operatorname{rad}(m)}\frac1{\varphi(g)}
  \sum_{(k,m)=1}\frac{\mu^2(k)c_k(N)}{\varphi(k)^2}=S_N(m).
\]
左边局部因子在 \(p\mid m\) 处从 \(p(p-2)/(p-1)^2\) 变为 \(p/(p-1)\)，比值为 \((p-1)/(p-2)\)。这一步只看不同素因子，允许 \(m\) 有任意重数。截断与积分尾的总误差除以 \(Y\)，由 \(\int_{|s|>2Q/q}|F_\Phi(s)|ds\ll (q/Q)^{1/2}\) 控制在
\[
 \ll Q^{-1/2}\prod_{p\mid m}\left(1+\frac{\sqrt p}{p-1}\right)
        \prod_p \left(1+\frac{\sqrt p\,|c_p(N)|}{(p-1)^2}\right)
 \ll_\eta Q^{-1/2} X^\eta .
\]
对任一固定 \(\eta>0\)，第二个乘积中 \(p\nmid N\) 的部分绝对收敛，其余两个有限乘积在逐个充分大的 \(p\) 处可用 \(p^{\eta/4}\) 上界。由光滑素数定理，\(\sum_v(\log v)w(v/Y)=(\int w+o(1))Y\)，所以主特征部分满足所需相对精度。

## 4　所有其余特征的统一前缀估计

设非主特征的本原来源为 \(\xi\bmod r,\ r>1,\ k=rj\)。连同 (3) 的外因子在内，其系数绝对值至多
\[
          \frac1{\varphi(g)}\frac r{\varphi(r)^2}
                    \frac{\mu^2(j)|c_j(N)|}{\varphi(j)^2}.          \tag{4}
\]
这由 \(c_p(N-x)=p1_{x=N\bmod p}-1\) 在模 \(p\) 单位群上的展开与中国剩余定理得到。振幅外与 \(m\) 有关的变量为
\[
       1_{g\mid m}\,1_{(j,m)=1}\,\xi(m)\xi(v)
\]
以及 \((m,N)=1\) 的限制，\((r,m)=1\) 已含在 \(\xi(m)\) 内。固定 \(g,j\)，模数的互素和截断条件如 \((r,gj)=1,\ grj\le Q\) 可放进只依赖 \(r,\xi\) 的系数。

在 \(r\le X^\tau\) 用 \(\mathcal G\) 的 [显式公式](https://kskedlaya.org/18.785/errorbounds.pdf#page=4) 给任一部分和
\(\sum_{v\le z}(\log v)w(v/Y)\xi(v)\ll \sqrt Y L^{O(1)}\)。
分部求和恢复振幅，因 \(\int |F_\Phi(s)|(1+|s|)ds\ll1\) 不损失幂。各 \(r\) 至多 \(\varphi(r)\) 个特征，故小导子部分逐 \(m\) 至多 \(X^\tau\sqrt Y L^{O(1)}=o(Y)\)。

在 \(r\asymp R\ge X^\tau/2\) 逐个固定 \(g,j,s\) 和分部求和端点 \(z\)。在对 \(m\) 求平方和时，先去掉不依赖 \(r,\xi\) 的指示，再用 [乘法大筛及其对偶](https://kskedlaya.org/18.785/largesieve2.pdf#page=1) 得
\[
 \sum_{m\asymp D}
 \left|\sum_{r\asymp R}\sum_{\xi\bmod r}^{*}
        a_\xi \xi(m) \sum_{v\le z}(\log v)w(v/Y)\xi(v)\right|^2
 \ll L^{O(1)}\frac{(D+R^2)(Y+R^2)Y}{R^2},\qquad
           |a_\xi|\le r/\varphi(r)^2 .
\]
分部求和的端点振幅与导数放在特征求和之外，模长分别至多 1 和 \(O(|s|/Y)\)。三角不等式恢复各项只付对数幂，因为
\[
 \sum_{g\le Q}\frac1{\varphi(g)}\ll L,\qquad
 \sum_{j\le Q}\frac{\mu^2(j)|c_j(N)|}{\varphi(j)^2}\ll L^{O(1)} .
\]
注意第一项已对全部可能的 \(g\) 求和，不需要对每个 \(m\) 的不同素因子数设上界。除以 \(DY^2\)，得到的平方误差至多
\[
 L^{O(1)}(R^{-2}+D^{-1}+Y^{-1}+R^2/X)
                 \ll L^{O(1)} X^{-2\tau}.
\]
故对每个固定 \(N\)，每箱至多 \(O_{\rho}(D X^{-3\tau/2})\) 个互素 \(m\) 的主弧误差超过固定的 \(\rho Y\) 小常数倍。


## 5　四分之一次方附近的伸缩

写 \(E=P-P_0\)，设 \(|\lambda-1/4|\le2c\)。沿 [r14red 第 6 至 8 节](r14red.md) 的单余素数版本，只需检查所有指数可在当前范围内一致。对 \(Z\) 取内主弧 \(Q_Y=.01\sqrt Y\) 带光滑截断，写 \(Z=Z_0+B_1\)。光滑显式公式及 Mellin 估计给
\[
 \|E\|_\infty\ll_\eta X^{3/4+\eta},\quad
 \|B_1\|_\infty\ll_\eta Y^{3/4+\eta},\quad
 \|E\|_2^2\ll X L^{O(1)},\quad
 \|B_1\|_2^2\ll Y L^{O(1)} .
\]
其中矩形 \(P_0\) 的遗漏主项至多 \(XL/Q\)，已被吸收。对 \(Z_0\) 的内弧分母 \(r\le Q_Y\)，外层网格大小 \(mr\ll D\sqrt Y\le X^{2/3}\)。所以该稿式 (5) 的网格估计逐个平移有效，内主项部分给出
\[
   \sum_{m\asymp D}\int |E(\alpha)|^2 |Z_0(m\alpha)|^2\,d\alpha
         \ll_\eta X^{2+4\tau+\eta}.
\]
内余项部分先从 \(\sum_{m\asymp D}|B_1(m\alpha)|^2\) 剔除常数模式，再用非零频率 \(n=mk\) 的约数界，见该稿式 (7)。由 Cauchy 得
\[
 \sum_{m\asymp D}\int |E(\alpha)|^2 |B_1(m\alpha)|^2\,d\alpha
    \ll_\eta X^\eta\left(X^2+X^{5/4}D^{1/2}Y^{5/4}\right).
\]
这些式子中 \(\eta>0\) 可任意小，已吸收重选原估计中小参数的损失。对 \(N\) 用 Parseval 后除以 \(DY^2\)，每个箱的归一化总平方至多
\[
     O_\eta\left(X^\eta(X^{\lambda+4\tau}
                             +X^{1/2+\lambda/4})\right).           \tag{5}
\]
在 \(\lambda=1/4\) 时第二个幂指数是 \(9/16\)。

## 6　二分之一次方附近的伸缩

现在 \(|\lambda-1/2|\le2c\)。这里可直接用 [r13red 第 5 节、第 9.1 节](r13red.md) 的弧内和弧外估计。下面把所需算式列出。对弧块 \(q\asymp R,\ 1+X|\beta|\asymp T,\ H_0=RT\ll Q\)，有
\[
 \int_{\rm block}|E|^2\ll_\eta X^\eta R^2T^2,\qquad
 \sup_{\rm block}\sum_{m\asymp D}|Z(m\alpha)|^2
                        \ll DY^2 L^{O(1)}/H_0 .
\]
第一式可在每个 \(q\) 上对分子用特征正交。一个本原来源的余项至多 \(\sqrt{XT}L^{O(1)}\)，由 r14red 第 6 节的单因子 Mellin 估计。对全部可逆分子，余项模平方之和至多 \(O(qXT L^{O(1)})\)，因为每个 Gauss 和的平方至多 \(q\) 且特征数至多 \(\varphi(q)\)。乘弧长 \(O(T/X)\) 并对 \(q\) 求和即得。第二式为该稿 Gram 行和估计，所需条件 \(H_0\ll\min(D,Y)\) 成立。弧外对第二式取 \(H_0=Q\)，第一式改用 \(\int |P|^2\ll XL\)。故对 \(N\) 的归一化总平方至多
\[
     O_\eta\left(X^\eta(Q+X/Q)\right)
                     \ll_\eta X^{1/2+2\tau+\eta}.                   \tag{6}
\]
这两式中的余项都是 \(\int E(\alpha)Z(m\alpha)e(-N\alpha)d\alpha\)，未对 \(N\) 可变的振幅直接使用正交。

## 7　归并箱和量词

取 \(\eta=\tau\)。若当前箱中超过 \(D X^{-\tau}\) 个前缀的余项超过 \(\rho Y\) 的某个固定小比例，则该中心已消耗至少 \(c_\rho X^{-\tau}\) 的归一化平方。由 (5)，第一段此类中心数至多
\[
 O_\rho\left(X^{9/16+c/2+2\tau}+X^{1/4+2c+6\tau}\right).
\]
由 (6)，第二段此类中心数至多 \(O_\rho(X^{1/2+4\tau})\)。合并两套光滑权和 \(O_\rho(L)\) 个箱后仍在定理的容许范围内。取足够小的余项比例，与第 4 节的主项误差合并即得 (2)。对任一原始区间 \([D,2D]\)，它所交的 \(m\) 箱个数仅为 \(O_\rho(1)\)，全部坏前缀之和不超过 \(D X^{-\delta}\)。证毕。

以上定理不要求 \(m\) 在开区间内均匀随机选取。对于任何特定的有限模板，应在同一个中心的好前缀全集中扣除坏点与模板命中概率的乘积。例外只对中心总数进行控制，仍不能排除单个特定中心。

