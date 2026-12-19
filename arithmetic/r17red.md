# 一个中心能否迫使邻近中心同时异常

这里检验一条逐中心证明路线。把外面的真素数只通过计数主项、局部特征和的平方根界、若干进度类及共同二次矩来认识，另一端保留真正的素因子、标签和乘积预算。能否从同一批外行在一个中心的低能量，推出很多别的中心也低能量？

以下给出两个**合成整数集合**，在各自列出的观测下，单个异常可与整段相邻中心的高能量共存。所有中心共享一张零一表。本文没有把合成外行当作素数，也没有构造冻结题的反例。对真素数，本稿未排除传播，也未证明传播。相比 [前稿](r16redmask.md)，现在让整套合法权的最小能量精确为零，并逐个证明周边中心的下界。

## 1　定量结论

固定充分大的偶整数 N，写
$$
 L=\log N,\qquad \ell=\log L,\qquad I=(N/3,2N/3),\qquad
 \mathcal J=[.99N,1.01N].
$$
$S(M)$ 是 [r15twin](r15twin.md) 含素数 2 的奇异级数，$H(M)=S(M)N/L^2$。对集合 $\mathcal B\subset I\cap\mathbb Z$ 和偶数 $M\in\mathcal J$，仅将外行 p 改为 $\mathcal B$ 中的元素，仍要求 $M/3\le p\le2M/3$。令
$$
 A_M(p)=\{r\text{ 素数}:r\mid M-p,\quad r^3\le M\},\quad
 f_{M,w}(p)=\sum_{d\mid\prod_{r\in A_M(p)}r}w_d,\qquad
 E_M(w)=\sum_{p:\ A_M(p)\ne\varnothing}f_{M,w}(p)^2 .
$$
求和按上述外行及窗口进行。$w_1=1$，非常数列仅允许平方自由、全部素因子可见且 $d^2\le M$ 的 d。下界允许实权，零能量证书只用整数权。

下表的每一行描述一种集合的保证。常数 $C_0>0$ 取足够大，$\lambda=\exp(-C_0 L/\ell)$ 在第二行使用。$\Phi$ 是任一固定紧支撑于 $(1/3,2/3)$ 的光滑函数，$T_\chi=\sum_{p\in\mathcal B}(\log p)\Phi(p/N)\chi(p)$。最大值取模 N 全部非主特征。

| 版本 | 中心 N | 小素数界 z | $\lambda$ | $\max_{\chi\ne0}|T_\chi|$ |
|---|---|---:|---:|---:|
| A | 每个充分大偶 N | $L$ | 1 | $\ll_\Phi\sqrt N\exp(O(L/\ell))$ |
| B | 有素数 $s\in(\ell,\sqrt L]$ 不整除 N | $\ell$ | $\exp(-C_0 L/\ell)$ | $\ll_\Phi\sqrt N L$ |

在 $N\in[X,2X]$ 中，不满足 B 条件的 N 至多 $O(X\exp(-c\sqrt{\log X}))$ 个。由素数定理，这些整数都含有 $\log\log(2X)<s\le\sqrt{\log X}$ 内全部素数的乘积，且该乘积至少为 $\exp(c\sqrt{\log X})$。

每种可用版本均存在一张满足以下全部结论的表。

1. 每个 $p\in\mathcal B$ 都与 N 互素。对 $m\le N$，只要 m 的素因子均不超过 z 或整除 N，则所有非单位类为空。对任一单位类 a 及 $I'\subset I$ 为子区间，有
$$
 \sum_{\substack{p\in\mathcal B\cap I'\\p\equiv a\bmod m}}\log p
       = |I'|/\varphi(m)+O(\sqrt N L).
 \tag{1}
$$
这里 $|I'|$ 表示长度。特别地 $T_0=N\int\Phi+O_\Phi(\sqrt N L)$，$\#\mathcal B\sim N/(3L)$。表内的特征和界成立，且
$$
 \sum_{\chi\bmod N}|T_\chi|^2
       =\varphi(N)NL\bigg(\int|\Phi|^2+o_\Phi(1)\bigg).
 \tag{2}
$$
2. 在 N，既没有 $p,p'\in\mathcal B$ 满足 $p+p'=N$，也没有 $p\in\mathcal B$ 使 $N-p$ 为真素数。全部外行均有非空标签，存在一套合法权使全部读数同时为零。
3. 对同一张表和**每个** $M\in\mathcal J$ 中异于 N 的偶数，有
$$
 \begin{aligned}
 \#\{p\in\mathcal B:\ M-p\text{ 为真素数}\}&\gg\lambda H(M),\\
 \#\{p\in\mathcal B:\ M-p\in\mathcal B\}&\gg\lambda^2 H(M),\\
 \inf_w E_M(w)&\gg\lambda H(M).
 \end{aligned}                                                     \tag{3}
$$
前两行只计 $p,M-p$ 都位于 $[.45M,.55M]$ 的情形。第三行下界只用补数为两个或三个互异真素数乘积的行。即使另行扣除两端均不可见的半素数，第三行也不受损。

上述存在定理无需 GRH。第二版的平方根乘单对数界与 [r16red 第 4 节](r16red.md) 用于外变量的光滑界同阶。允许 B 的稀疏例外是一处实际限制。

## 2　指定会失效的中心及合法权

取两个不交的素数集
$$
 \mathcal R=\{r:r\le L\text{ 或 }r\mid N\},\qquad
 \mathcal Q=\{q:L<q\le10L,\quad q\nmid N\}.
$$
由素数定理及 $\sum_{q\mid N}\log q\le L$，$\#\mathcal Q\asymp L/\ell$，$\#(\mathcal R\cup\mathcal Q)\ll L/\ell$。这里和下文对 $r\mid N$ 且 $r>L$ 用每个因子至少消耗 $\ell$ 的对数预算。

对 $p\in I\cap\mathbb Z$ 定义 $B_1(p)$ 为下述条件的指示函数。
* p 避开 $\mathcal R\cup\mathcal Q$ 的所有素因子。
* 恰好有一枚 $q\in\mathcal Q$ 使 $p\equiv N\bmod q$。

条件在整数上的周期密度为
$$
 \rho_1=\prod_{r\in\mathcal R}(1-1/r)
         \prod_{q\in\mathcal Q}(1-2/q)
         \sum_{q\in\mathcal Q}\frac1{q-2}
     \asymp \ell^{-2}.                                               \tag{4}
$$
这里用 Mertens 乘积，$\sum_{q\in\mathcal Q}1/q\asymp1/\ell$，以及 $\sum_{r\mid N,r>L}1/r\ll1/\ell$。

B 版另取表中一枚 s，令 $\mathcal R_0=\{r:r\le\ell\text{ 或 }r\mid N\}$。定义 $B_0(p)$ 指示 p 避开 $\mathcal R_0$ 所有素因子且 $p\equiv N\bmod s$。其密度
$$
        \rho_0=s^{-1}\prod_{r\in\mathcal R_0}(1-1/r)
            \gg 1/(\sqrt L\,\ell).
$$
因为 $\mathcal R_0\subseteq\mathcal R$。在每一版，独立选取各整数 p，入选概率为
$$
       \frac{a(p)}{\log p},\qquad
       a(p)=\lambda B_1(p)/\rho_1+(1-\lambda)B_0(p)/\rho_0.           \tag{5}
$$
A 版第二项省略。两种概率均为 $o(1)$，两项支撑允许相交。

A 版取 $w_q=-1$ 对所有 $q\in\mathcal Q$，其余非常数权为零。B 版另加 $w_s=-1,\ w_{sq}=1$。因 $sq\le10L^{3/2}$，所有这些列均合法。写 $h=\#\{q\in\mathcal Q:q\mid N-p\}$，则 A 版读数为 $1-h$，B 版为
$$
                (1-1_{s\mid N-p})(1-h).
$$
在各自的支撑上都恒为零。补数有一枚指定小因子，故不是素数。两枚第一类外行不能相加为 N，因为其一要求对方能被 $\mathcal Q$ 中某枚素数整除。若其中有一枚属于第二类，则另一枚必须能被 s 整除，但两类均避开 s。这就得到了第 2 条，无需随机估计。

## 3　进度类及特征和

将 $B_i$ 的同余条件逐素数展开，得到系数为正负 1 的进度类之和，允许同类重复。$B_1$ 先指定唯一命中的 q，余下每枚素数有至多三个选项，项数至多
$$
     \#\mathcal Q\cdot 3^{\#(\mathcal R\cup\mathcal Q)}
                    \le\exp(C L/\ell) .
$$
$B_0$ 的对应项数若只展开 $\{r:r\le\ell,\ r\nmid N\}$，则至多 $2^{\pi(\ell)}=L^{o(1)}$，再展开整除 N 的素数后仍至多 $\exp(C L/\ell)$。这里不要求所有素数的乘积小于 N。每个合并的进度类在任意子区间的计数等于其周期密度乘长度再加 $O(1)$，即使周期超过区间长也成立。因此在 (1) 允许的每个单位类中，$B_i$ 的计数等于 $\rho_i |I'|/\varphi(m)+O(\exp(C L/\ell))$。确切的密度来自这些 m 只涉及本来要求避开零类的素数。由 (5)，式 (1) 对期望成立，误差甚至为 $N^{o(1)}$。

再看非主特征。对任意 $(k,N)=1$、剩余类 b 及模 N 非主特征 $\chi$，有一致估计
$$
 \left|\sum_{p\equiv b\bmod k}\Phi(p/N)\chi(p)\right|
           \ll_\Phi \sqrt N .                                      \tag{6}
$$
此处 p 遍历整数。设 $\chi$ 由导子 f 的本原特征 $\chi^*$ 提升。对整除 N 但不整除 f 的素数用容斥，令 e 为其中任一平方自由乘积，则 $e\mid N/f$。代入 $p=e(b'+kj)$ 后，特征因子除一个模长 1 的数之外为 $\chi^*(j+c)$，其中 $kc\equiv b'\bmod f$。对 j 用 Poisson 求和和本原 Gauss 和，零频消失，尺度 $T=N/(ek)$ 上贡献至多
$$
          C_\Phi \frac{T}{\sqrt f}
                  \sum_{h\ne0}(1+|h|T/f)^{-2}
                 \ll_\Phi\sqrt f.
$$
因 $\tau(N/f)\le2\sqrt{N/f}$，得 (6)。这一步也可以直接对周期特征作有限 Fourier 展开。

在 (5) 的特征和期望里，整除 N 的素数由 $\chi$ 自行排除。其他同余条件展开后，(6) 给出
$$
 |\mathbb E T_\chi|
 \ll_\Phi \sqrt N\left(
     \lambda\exp(C_1L/\ell)
       +(1-\lambda)L^{1/2+o(1)}\right).                              \tag{7}
$$
式中 $C_1$ 可取为绝对常数，光滑函数只影响隐常数。B 版选 $C_0>C_1+1$。

最后统一控制随机抽样。对所有子区间以及 (1) 的进度类，对模 N 的全部特征，分别考察 $\log p$ 乘类指示函数或 $\chi(p)$ 的随机和。单项模长 $O(L)$，方差之和 $O(NL)$，因为 (1) 取 $m=1$ 的期望已证。对实、虚部施 Bernstein 不等式，偏离期望超过 $C_2\sqrt N L$ 的概率可取小于 $N^{-10}$。所有不同子区间及测试的组合数为 $O(N^4)$，故以概率 $1-o(1)$ 同时达标。对特征和的随机误差再作部分求和即可乘入任意固定 $\Phi$，因此不必对光滑函数族取并集。现在 (1) 及表内的特征和界成立。由 $(p,N)=1$、模 N 剩余类在 I 内不重复及 (1) 的部分求和，
$$
 \sum_{\chi\bmod N}|T_\chi|^2
  =\varphi(N)\sum_{p\in\mathcal B}(\log p)^2|\Phi(p/N)|^2
  =\varphi(N)NL\bigg(\int|\Phi|^2+o_\Phi(1)\bigg),
$$
得到 (2)。

## 4　每个相邻中心都有足够多的真素因子行

固定 $M\in\mathcal J$ 为异于 N 的偶数。令 u、t 分别遍历
$$
      N^{.26}<u\le N^{.27},\qquad N^{.28}<t\le N^{.29}
$$
内不整除 $NM$ 的素数。取 $d=1,u,t,ut$ 任一种，$V=M/d\gg N^{.44}$。下面一致证明
$$
 \#\{v\in[.45V,.55V]\text{ 素数}: B_1(M-dv)=1\}
            \gg \frac{V}{L} S(M)\rho_1 .                           \tag{8}
$$
此时 $p=M-dv\in[.45M,.55M]\subset I$。为此只选 $\mathcal Q$ 中 $q\nmid M-N$ 的素数作为唯一命中点。因 $M-N\ne0$，这些 q 仍有 $\gg L/\ell$ 枚，去掉的总对数权至多 L。给定 q，要求
$$
                     v\equiv (M-N)d^{-1}\pmod q.
$$
这是单位类，且 $p\equiv N\not\equiv0\bmod q$。

先仅处理 $r\in\mathcal R$ 中 $r\le L^3$ 的素数和 $\mathcal Q\setminus\{q\}$。它们都与 d 互素。前一组在模 r 的单位类上禁 $v\equiv M/d$，若 $r\mid M$ 则不禁。后一组还禁 $v\equiv(M-N)/d$，只计不同的单位类。记禁去单位类的数目为 $\nu_r\in\{0,1,2\}$，$\nu_2=0$。该筛的主因子满足
$$
 \prod_r\left(1-\frac{\nu_r}{r-1}\right)
                 \asymp S(M)/\ell .                                \tag{9}
$$
事实上 $r\le L$ 时，除以 $1-1/r$ 后恰为奇异级数在 r 的局部因子。所有大于 L 的相关素数的倒数和均为 $O(1/\ell)$，这里包括整除 N 或 M 的大素数，以及 $\mathcal Q$ 中的素数。奇异级数中其余大素数的尾损失只涉及平方倒数。

为避免把独立性当成分布定理，下面给出截断余项。设 $K=2\lceil\ell\rceil+1$，用到 K 阶的交替容斥给下界。主项中各阶取绝对值之和的 K 阶以后尾部至多
$$
        \sum_{j>K}\frac{\big(\sum_r \nu_r/(r-1)\big)^j}{j!}
        \le \sum_{j>K}\frac{(C\log\ell)^j}{j!}
        \ll_A L^{-A}
$$
对任意固定 A 成立。每个截断模数为 $q\prod r$，至多 $10L^{3K+1}=N^{o(1)}$，每个模数下单位类数量至多 $2^K\ll L^2$。固定 q 后，各不同素数子集给不同模数。用 [Bombieri–Vinogradov 定理，Maynard 式 (1.1)](https://arxiv.org/pdf/2006.07088#page=1) 的最大互素类版本，在 $.45V,.55V$ 两端相减。全部误差可取为 $O(V/L^{10})$。主项为素数总数除以 $q-1$ 后乘 (9)，故至少有
$$
                       c\,V S(M)/(qL\ell)
$$
枚合格 v。这个应用只用通常的无条件定理，且 $V\gg N^{.44}$，固定 M、d 时的类可随模数变化。

剩余 $r\mid N,\ r>L^3$ 对每个 r 至多损失 $O(V/(qr)+1)$，因为 $r\nmid d$。总共 $O(V/(qL^2\ell)+L)$，可吸收。对各 q 求和，唯一命中使集合两两不交，且 $\sum_q 1/q\gg1/\ell$。结合 (4) 得到 (8)。

利用 (5)，这些 v 对应的不同外行在抽样后期望至少为
$$
             c\,\frac{\lambda}{\rho_1 L}\cdot
                  \frac{V S(M)\rho_1}{L}
                \gg \lambda H(M)/d .                               \tag{10}
$$
对每个 M、d，右侧至少 $N^{.44-o(1)}$。不同 v 对应不同 p，故由独立 Bernoulli 和的下尾界，全部多项式个 M、d 同时取得期望下界的一半，概率为 $1-o(1)$。这一步不要求不同中心或不同 d 相互独立。$d=1$ 即得 (3) 第一行。

## 5　三标签的共享费用

对 $d=u,t,ut$，各补数 $dv$ 的可见标签恰为 d，因为 $v\ge.45M/d>M^{1/3}$，且 $u,t<M^{1/3}$。记这些标签的读数为 $f_u,f_t,f_{ut}$。因 $ut\ge N^{.54}>\sqrt M$，乘积列被排除。因此
$$
      1=f_u+f_t-f_{ut},\qquad f_u^2+f_t^2+f_{ut}^2\ge 1/3 .
$$
由 Mertens 定理，上述两个素数带内的倒数和均有固定正下界和固定上界。去除 $NM$ 的素因子只损失 $o(1)$。给 u、t 分别赋正比于 $1/u,1/t$ 的概率，独立抽样。由 (10)，三类标签互不相交，且各 d 的行数至少为 $c\lambda H(M)/d$。所以
$$
    E_M(w)\ \ge\ c'\lambda H(M)\,
      \mathbb E_{u,t}(f_u^2+f_t^2+f_{ut}^2)
         \ \gg\ \lambda H(M).
$$
单轴读数按概率归一化后只出现一次，不按可以配对的另一轴数目放大。得到 (3) 第三行。不同的 w 共享这个下界。

## 6　两端都用同一张零一表

再证明 (3) 第二行。先只在第一类支撑上计数。选 $\mathcal Q$ 中两枚不同素数 $q_1,q_2$，均不整除 $(M-N)(M-2N)$。两因子均非零，所以仍有 $\gg L/\ell$ 枚可选素数。要让 $p,p'=M-p$ 分别命中 $q_1,q_2$，规定
$$
              p\equiv N\bmod q_1,\qquad
              p\equiv M-N\bmod q_2.
$$
由于选择时的两条排除，在这两个素数上，p、$p'$ 都避开零类，且没有额外命中。其余 $\mathcal Q$ 中的素数，禁去 p 的 $0,M,N,M-N$ 四类，可能重合。$\mathcal R$ 中的素数只禁 $0,M$。在 $p\in[.45M,.55M]$ 上按中国剩余定理计数。与第 3 节相同，逐素数展开后全部误差为 $\exp(O(L/\ell))$。密度为
$$
  \frac{1}{q_1 q_2}
   \prod_{r\in\mathcal R}\left(1-\frac{\#\{0,M\}\bmod r}{r}\right)
   \prod_{q\in\mathcal Q\setminus\{q_1,q_2\}}
       \left(1-\frac{\#\{0,M,N,M-N\}\bmod q}{q}\right)
      \ \asymp\ \frac{S(M)}{q_1q_2\ell^2}.
$$
花括号中的数量按不同剩余类计算。第一项乘积除以 $\prod_{r\in\mathcal R}(1-1/r)^2$ 恰给截断的奇异级数，第二项乘积为 $1+O(1/\ell)$。对有序的不同 $q_1,q_2$ 求和，每个有序对 $p,p'$ 仅出现一次，故有 $\gg N S(M)\rho_1^2$ 对。去掉对角及次序后量级不变。

固定 M，不同无序对之间没有公共成员。所以 (5) 的独立入选给符合条件的无序对数期望 $\gg\lambda^2 H(M)$，指数下尾界允许同时遍历所有 M。与前文的高概率事件取交集，得到所需的同一张表。证毕。

## 7　这项检验排除了什么

取 [r16red](r16red.md) 规定的各尺度。每一条拟配对的补数 n 全部由大于 $10L$ 的素因子组成。N 处的两个支撑都要求 $N-p$ 有不超过 $10L$ 的素因子，因此原稿每一类试验都完全没有配对。若像该稿第 9 节那样使外权与 n 的支撑分离，两个方向的特征正交恒等式也同时成立。B 版提供相同量级的外变量光滑上界及 Parseval 量，给内变量使用原稿的局部 GRH 后，原稿基于这些信息的非对角相关必要条件仍能同时满足。这里没有给合成外变量配上真实 Dirichlet 零点。

更具体地，在 B 版沿用 [r16red 第 4 节](r16red.md) 的 $b_\chi,K_{\chi\psi},\mathcal P'$，只把 $P_\chi$ 换为 $T_\chi$。固定 $\epsilon$ 及同稿的五类测试。假设对内变量有同稿的局部 GRH 输入，则每一类都有
$
 \Re\sum_{(\chi,\psi)\in\mathcal P'}
       \chi(-1)\psi(-1)K_{\chi\psi}=1+o(1).
$
事实上对每个 d 都有 $A_d=0$，因此全体非主特征对的和恰为 $\mathbb E|b_0(d)|^2=1+o(1)$。同稿 (3) 对 $T_\chi$ 仍成立，因为 $\chi$ 非主时只用到光滑平方根乘对数上界，$T_\chi$ 不依赖 d。故同一删去估计仍成立。这个版本同时达到五类的相关要求，观察的是该稿第 5 节的**低均值分支**，并未仿造另一分支的负协方差。

全部低阶矩也有相应的直接上界。例如 B 版对每个固定 $k\ge1$，
$$
 \sum_{\chi\ne0}|T_\chi|^{2k}
  \ \ll_{\Phi,k}\ \varphi(N) N^k L^{2k-1}
$$
由最大值与 (2) 即得。对不同测试共享同一外变量，由 Cauchy 产生的交叉矩仍受这些界控制。把每个 d 对应的特征向量作 Gram 矩阵时，秩仍不超过测试的 d 数。这些上界和秩限制没有自动排除单个异常。

一个可直接辨别合成表的观察是模 $\mathcal Q$ 中素数的偏差。举 A 版为例，在 $p\equiv N\bmod q$ 的类，先按第一类支撑的周期密度，再条件于已被支撑选中，命中 q 的概率为
$$
 \frac{(q-2)^{-1}}{\sum_{r\in\mathcal Q}(r-2)^{-1}}
     \asymp\frac{\ell}{q}.
$$
相对于互素类均匀预测的 $1/(q-1)$ 已多出无界因子。上述计数误差由第 3 节的展开及同一个 Bernstein 界控制。真实素数在这些模数下有远强于此的均匀性。因此该构造**没有**同时保留外变量真正的素数支撑、全部小模数的强分布、真实零点相位，也没有排除利用那些条件证明实际题目的可能。它说明，单个中心的低能量往邻近中心的传播如果存在，还要使用比本文保留的统计数据更细的依据。

## 8　形式化边界

[IsolatedWindow.lean](lean/IsolatedWindow.lean) 的 $\texttt{Xinghan.Isolated.isolated\_zero}$ 把第 2 节的两种机制放在同一条有限命题里。两组允许列的素数集合记为 S、Q。S 在 A 版为空，在 B 版为单点。若两组不交、素数可见、跨组两列之积合乎预算，且每行在至少一组中恰好命中一次，该定理调用已有的 $\texttt{realizeWeights}$，证明存在真正的有限支撑有理权，满足 $\texttt{allowed}$ 且 $\texttt{energy}=0$。同文件的 $\texttt{neighboring\_bound}$ 核验第 5 节按两轴独立概率加权的 $1/3$ 下界，输入为有理读数和有理概率。已在 Lean 4.36.0 上独立检查。密度构造、进度类分布、概率及解析估计均为纸笔论证。

