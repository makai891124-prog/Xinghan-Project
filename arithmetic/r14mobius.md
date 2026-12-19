# 共享面的真实代价与最大公因数二次矩

这是一份条件性纸笔推导。符号沿用 [r14reuse.md](r14reuse.md)，特别是 \(S=S_N,\ H=SN/(\log N)^2,\ M=H/\sqrt N\) 及真实行的加权频数 \(m_z\)。下界使用与 [r14prefix.md](r14prefix.md) 相同的全导子临界线输入 \(\mathcal G\)，不从冻结题的局部 GRH 推出。本文从大批不同阶的标签同时消元。核心是限制可见素因子的对数分布，使每个被反复使用的面的总负担尽量小。选取分布的思路参考 [de la Bretèche 与 Munsch 对正权最大公因数和的研究](https://arxiv.org/abs/1812.03788)。这里给出适合指定素因子范围、指定窄窗和坏面删除的独立证明。

## 1　结论

令 \(L=\log N,\ \ell=\log L,\ X\le N\le2X\) 为偶中心。给定 \(\varepsilon>0\) 和固定 \(0<\rho<1\)，在 \(\mathcal G\) 下，除 \(O_{\varepsilon,\rho}(X^{3/5+\varepsilon})\) 个中心外，
\[
       \boxed{\displaystyle
        \mathcal E_z\!\left(\rho\,\frac23 M\right)
                     \gg_{\rho} H L^{-0.1666}}                         \tag{1}
\]
对 \(0\le z\le1\) 同时成立。第 7 节给出特殊中心的 \(O_\rho(H/\ell)\) 上界。这里仍有对数级的间隙。

更一般地，固定 \(0<b<1\)。给定任一无平方因子的
\[
  P\le \exp(2 L^b),\quad (P,N)=1,\quad p\mid P\ \Longrightarrow\ p\le L ,
\]
允许 \(P=1\)。在同样的例外范围外，记 \(J_z(P)=\prod_{p\mid P}h_z(p)\)，则
\[
    \mathcal E_z\!\left(\rho\,\tfrac23 M J_z(P)\right)
          \gg_\rho
    \frac{H L^{-0.1666}}{\displaystyle\sum_{B\mid P} B/J_z(B)} .     \tag{2}
\]
这里 \(P\) 可以因中心而异。起始阈值可依赖全部固定参数。式 (1) 取 \(P=1\)，此时门槛没有乘上 \(P_z(L;N)\)。取 [r14reuse 第四节](r14reuse.md) 的 \(P\) 时，式 (2) 可以省去逐个组合平方所付的 \(2^{\omega(P)}\) 和若干对数因子，但采用了不同的中心例外上界。

## 2　对所有前缀尺度的一次性估计

给定固定相对精度 \(0<\lambda_0<1\)，存在 \(\delta,s>0\)。除 \(O_{\varepsilon,\lambda_0}(X^{3/5+\varepsilon})\) 个中心外，对每个 \(1\le D\le X^{1/2+s}\)，[r14prefix 式 (1)](r14prefix.md) 的坏互素前缀在 \([D,2D]\) 内至多 \(D X^{-\delta}\) 个。特别是完整的坏前缀倒数和为 \(O(X^{-\delta}\log X)\)。这是该稿同一计算的以下插值。

取 \(\tau=\min(\varepsilon,.01)/100,\ s=\tau/10,\ \delta=\tau/20\)，按原稿取固定比例箱，允许指数边界移动不超过 \(s\)。记 \(\theta=\log_X D\)。在 \(\theta\le .4\) 的部分先取 \(Q=X^{1/2-2\tau}\)。主弧系数沿用该稿第 3–4 节。对 \(\theta\ge\tau\)，其双大筛平方界是对数幂乘 \(X^{-\tau}\)，因为 \(D^{-1}\le X^{-\tau}\)。对 \(\theta<\tau\)，由 \(Q/\sqrt{X/D}\le X^{-3\tau/2}\) 可将 GRH 小导子处理直接用到 \(Q\)。剩余弧的归一化总平方如下。

* \(\theta<\tau\) 时，每个前缀用 \(\|E\|_\infty\ll_\eta X^{3/4+\eta}\) 与 Parseval 得 \(X^{1/2+\theta+O(\eta)}\)，见 r13small 第 5 节。
* \(\tau\le\theta\le .4\) 时用 r14prefix 第 5 节，得 \(O_\eta(X^\eta(X^{\theta+4\tau}+X^{1/2+\theta/4}))\)。这里外层网格大小是 \(O(D\sqrt{X/D})\le O(X^{.7})\)。虽然 [r14red 第 7 节](r14red.md) 的网格式仅写到 \(X^{2/3}\)，其证明只需网格模数低于外层所有参与素数，\(O(X^{.7})\) 下仍逐字成立。傅里叶尾截断同样有效，因为 \(D(X/D)=X\)。最后 \(1/2+.4/4=3/5\)。

对 \(.4\le\theta\le .5+2s\)，取 \(Q=X^{.4-2\tau}\)。当前 \(v\gg X^{1/2-2s}>Q\)，主项计算不变，\(Q\le\min(D,X/D)\)。由 r14prefix 第 6 节得 \(O_\eta(X^{3/5+2\tau+\eta})\)。按箱左端选择分支，若箱跨界，常数比例不影响上述不等式。取 \(\eta\) 充分小，按坏前缀比例 \(X^{-\tau/4}\) 删去中心后，仍有余量吸收对数个箱和两套平滑上下界，得到本节声明。

## 3　有足够多的长标签，且坏的共享面可以删掉

选常数 \(0<\alpha<\beta<1/10\) 及充分小的相对误差 \(\lambda_0\)，满足 \((1-\lambda_0)/(1+\beta)>\rho\)。令
\[
 Z=\sqrt N/P,\quad I=((1+\alpha)Z,(1+\beta)Z].
\]
用 \(t\) 表示 \(I\) 中无平方因子、与 \(N\) 互素且全部素因子在 \((L,N^{1/3}]\) 内的整数。记全体这样的 \(t\) 的集合为 \(\mathcal T\)。有
\[
                       |\mathcal T|\gg_{\alpha,\beta} Z/\ell .       \tag{3}
\]
为证明下界，取 \(t=u q r\)，\(u\le N^{.04}\) 为无平方因子且全部素因子在 \((L,N^{.005}]\) 内，不整除 \(N\)（指每枚因子均不整除 \(N\)）。这些 \(u\) 的倒数和 \(\gg L/\ell\)。确实，完整的 Euler 积 \(\prod(1+1/p)\asymp L/\ell\)，因为移去 \(p>L,\ p\mid N\) 的倒数和仅为 \(O(1/\log L)\)。在归一化倒数分布中 \(\log u\) 的期望为 \(\sum \log p/(p+1)\le .006 L\)，故截断损失不超过固定比例。再取 \(q\in(N^{.19},N^{.20}]\) 素数不整除 \(N\)，倒数和有绝对正常数下界。给定 \(u,q\)，素数 \(r\in I/(u q)\) 的数量 \(\gg Z/(u q L)\)，即使去掉整除 \(N\) 者仍然成立。因 \(P=N^{o(1)}\)，\(r\) 的指数在 \((.25,.32)\) 内，三种来源不混淆。由唯一分解得到 (3)。

每个 \(t\) 给出一个顶层标签 \(Pt>\sqrt N\)，其每一非空真面可买。写任一面，包括顶层，为 \(D=B r,\ B\mid P,\ r\mid t\)。对所有 \(a\mid B^\infty,\ a\le\exp(2L^b)\)，要求前缀 \(m=Bra\) 满足第 2 节的精确估计。若不满足就删掉该 \(t\)。固定 \(B,a\)，每个坏 \(m\) 删掉至多 \((1+\beta) Z/r=(1+\beta)ZBa/m\) 个 \(t\)，而
\[
 \sum_{B\mid P}\sum_{a\mid B^\infty,\ a\le\exp(2L^b)}Ba=N^{o(1)} .
\]
由坏前缀倒数和，删除集合 \(\mathcal R\) 满足
\[
                       |\mathcal R|\le Z X^{-\delta+o(1)}.           \tag{4}
\]
这一步按坏面实际可能被复用的次数扣除，不要求不同顶层的诸面互异。

对每一保留的非空面，\(m_z(D)\) 至少包含 \(n=Da v\) 的各项，\(v>N^{1/3}\) 为素数，额外重数费用 \(z^{\Omega(a)}\)。对 \(a\) 求和如 [r14reuse 第 4 节](r14reuse.md)，因 \(\log a\) 的归一化期望为 \(O(\log L)\)，得到
\[
 m_z(B r)\ge (1-\lambda_0-o(1))
       \frac{H J_z(B)}{3 B r}
       \frac{\log N}{\log(N/(B r))}.                                \tag{5}
\]
这里可略去 \(r\) 的局部因子，因为不小于 1。若 \(r=t\)，对数比趋于 2，又因 \(h_z(p)\le p\)，\(J_z(B)/B\ge J_z(P)/P\)，故通过 (2) 的门槛。若 \(r\ne t\)，则 \(t/r>L\)，即使仅使用对数比 \(\ge1\) 仍有充分余量。

## 4　Möbius 符号为何不能直接省去共享成本

记 \(F=\rho\,\tfrac23 M J_z(P)\)。对任意 \(\mathcal A\subseteq\mathcal T\setminus\mathcal R\) 及 \(t\in\mathcal A\)，因 \(Pt>\sqrt N\) 且无平方因子，反演给出
\[
   \sum_{D\mid Pt}\mu(D) f_w(D)=\mu(Pt) w_{Pt}=0 .
\]
这里 \(f_w(1)=1\)。同一面 \(D\) 在各个恒等式中的符号仅取决于 \(D\)。若直接相加未乘 \(\mu(Pt)\) 的反演式，面的符号可能抵消，但常数项也变成 \(\sum_t\mu(Pt)\)，并无相应下界。

写 \(n_r=\#\{t\in\mathcal A:r\mid t\}\)。将常数项单独移到一边，其余按 \(D=B r\) 合并。由于 \(B\) 的素因子均不超过 \(L\)，\(r\) 的均大于 \(L\)，分解唯一。记 \(\mathcal E_z(F;w)\) 为给定 \(w\) 的能量。用 (5) 和带权 Cauchy 不等式，
\[
 \begin{split}
 |\mathcal A|^2
   &=\left|\sum_{\substack{B\mid P,\ r\ge1\\ Br>1,\ n_r>0}}
             \mu(B r)n_r f_w(B r)\right|^2\\
   &\ll \frac{\mathcal E_z(F;w)}{H}
     \left(\sum_{B\mid P}\frac{B}{J_z(B)}\right)
     \left(\sum_{r\ge1} r n_r^2\right).
 \end{split}                                                       \tag{6}
\]
最后一项恰等于
\(\sum_{t,t'\in\mathcal A}\sigma_1(\gcd(t,t'))\)，其中 \(\sigma_1(m)=\sum_{d\mid m}d\)。问题转化为在指定窄窗中选出有足够质量、而因子重合负担较小的一族 \(t\)。

## 5　选择素因子数目和分布

取
\[
 \theta=0.48154,\qquad h=\frac{\sqrt{1+4\theta}-1}{2},\qquad
 f=\theta-\theta\log\theta-1,\quad G=h^2+2h-2-2\theta\log h .
\]
称 \(t\) 规则，若对所有 \(2\le y\le 2Z\) 有
\[
  |\omega(t;y)-\theta\log\log y|\le 3\ell^{3/4},
 \quad \omega(t;y)=\#\{p\mid t:p\le y\}.
\]
取 \(\mathcal A\) 为 \(\mathcal T\setminus\mathcal R\) 中所有规则元素。则
\[
                      |\mathcal A|\ge Z L^{f-o(1)} .                 \tag{7}
\]

为证此式，回到第 3 节的 \(u q r\) 构造。对 \(L<p\le N^{.005},\ p\nmid N\)，独立地以概率 \(\theta/(p+\theta)\) 把 \(p\) 放入 \(u\)。每个无平方因子乘积 \(u\) 的概率正比于 \(\theta^{\omega(u)}/u\)。归一化因子
\(\prod_p(1+\theta/p)=L^{\theta+o(1)}\)。在上面的全部 \(y\) 上，\(\omega(u;y)\) 的均值一致地为 \(\theta\log\log y+O(\log \ell)\)，由 Mertens 估计及第 3 节对去掉素数的估计得到。总方差为 \(O(\ell)\)。按素数从小到大对去均值的独立指示量用 Kolmogorov 最大不等式，最大偏差超过 \(\ell^{3/4}\) 的概率是 \(O(\ell^{-1/2})\)。又有 \(\mathbb E\log u\le .006 L\)，故以有正常数下界的概率同时有 \(u\le N^{.04}\) 与全部偏差受控。

对以上 \(u\) 均有 \(\omega(u)=\theta\ell+o(\ell)\)，还原到倒数权，可以得到
\(\sum_u 1/u\ge L^{\theta-\theta\log\theta-o(1)}\)。再加入第 3 节的 \(q,r\) 使任一前缀计数最多多出 2，因而所得 \(t\) 均规则。按同一窄窗计数得到 \(Z L^{f-o(1)}\) 个，(4) 的删除量对此可忽略。得到 (7)。

## 6　同时控制小面与接近顶层的大面

下面证明
\[
            \sum_r r n_r^2 \ll Z^2 L^{\max(f,G)+o(1)} .           \tag{8}
\]
用到一个简单的加权和。若 \(w\) 为非负乘法函数，只支撑在无平方因子数上，且 \(w(p)\le1\)，则对 \(R\ge1\) 有
\[
  \sum_{R<r\le 2R}\frac{w(r)}r
     \ll\frac1{\log(2R)}
                 \prod_{p\le 2R}\left(1+\frac{w(p)}p\right).        \tag{9}
\]
对 \(R\ge 2\) 先在 \(\sum_{R<r\le 2R}w(r)\) 中插入
\(\sum_{p\mid r}\log p/\log R\ge1\)。抽出 \(p\)，对余数 \(a\) 用
\(\sum_{p\le 2R/a}\log p\ll R/a\)，再除以 \(R\) 即得。小 \(R\) 直接估计。用相同方法或按二进箱相加，对 \(0<h<1\) 固定、\(E\ge1\)，有
\[
           \sum_{e\le E}\mu^2(e)h^{\omega(e)}
                 \ll_h E(\log(2E))^{h-1}.                       \tag{10}
\]

**当 \(r\le\sqrt Z\) 时**，写 \(t=r e\)，则 \(e\asymp Z/r\)，\(\log e\asymp L\)。因 \(\omega(t)=\theta\ell+o(\ell)\) 且 \((r,e)=1\)，
\[
 n_r\le L^{-\theta\log h+o(1)}
        h^{\omega(r)}\sum_{e\ll Z/r}\mu^2(e) h^{\omega(e)}
      \ll L^{-\theta\log h+h-1+o(1)} h^{\omega(r)} Z/r .
\]
再用 \(\sum_{\rm squarefree\ } h^{2\omega(r)}/r\le L^{h^2+o(1)}\)（求和限于 \(r\le\sqrt Z\)，由 Euler 积），这部分对 (8) 的贡献至多 \(Z^2 L^{G+o(1)}\)。

**当 \(r>\sqrt Z\) 时**，令 \(j\ge0\) 为整数，按
\(2^{j-1}\le Z/r<2^j\) 分箱，按端点需要也可将等号对调。因 \(r\le(1+\beta)Z\)，所有 \(r\) 均已覆盖。取 \(y=2^{j+1}\)，故 \(e\le y\)。令
\[
 v=\min(1,\max(0,\log\log y/\ell)),\qquad
 a(r)=\omega(r;y),\qquad b(r)=\omega(r)-a(r).
\]
这里 \(y\le 4\sqrt Z\le 2Z\)，且 \(L^v\asymp j+1\)。对每个计入 \(n_r\) 的 \(t=r e\)，有
\[
 a(r)+\omega(e)=\theta v\ell+o(\ell),\qquad
 b(r)=\theta(1-v)\ell+o(\ell).
\]
因此对两个可能的余数 \(e,e'\)，前一条件可分别使用两次，后一条件只须使用一次。具体地，乘入
\(h^{2a(r)+\omega(e)+\omega(e')}\theta^{b(r)}\)
并补上逆因子，用 (10) 得
\[
 n_r^2\ll
 L^{-2\theta v\log h-\theta(1-v)\log\theta+(2h-2)v+o(1)}
       h^{2a(r)}\theta^{b(r)} (Z/r)^2 .
\]
置 \(R=Z/2^j\)，有 \(\log R\asymp L\)。按素数是否 \(\le y\)，在 (9) 中取 \(w(p)=h^2\) 或 \(\theta\)，用 Mertens 公式得到
\[
 \sum_{R<r\le2R}\frac{\mu^2(r)h^{2a(r)}\theta^{b(r)}}r
       \ll L^{-1+vh^2+(1-v)\theta+o(1)} .
\]
若箱端 \(2R<y\)，则 \(v=1+o(1)\)，同一上界依然适用。合并后，每箱对 \(\sum_r r n_r^2\) 的贡献至多
\[
       Z^2 L^{(1-v)f+vG-v+o(1)}
          \ll Z^2 L^{\max(f,G)+o(1)}/(j+1).
\]
所有 \(o(1)\) 在各箱一致，故对 \(j=O(L)\) 求和只多 \(O(\ell)=L^{o(1)}\)。完成 (8)。

将 (7)、(8) 代入 (6) 即得式 (2)，其中损失的对数指数为
\[
       \max(-f,G-2f)+o(1)<0.1666 .
\]
例如代入给定的 \(\theta\) 可得 \(0.166566<-f<0.166568\)，\(0.166559<G-2f<0.166562\)。这些舍入可用
\(\log x=2\sum_{j\ge0}u^{2j+1}/(2j+1),\ u=(x-1)/(x+1)\)
取前 20 项、余项绝对值至多 \(2|u|^{41}/(41(1-u^2))\) 验算。此处无需声称所选参数最优。

## 7　特殊中心的上界与剩余间隙

若 \(N\) 被每个 \(p\le L/5\) 整除，真实标签的素因子都大于 \(L/5\)。于是 \(J_z(d)=1+o(1)\) 一致成立，因为 \(d\le N\) 且大于 \(L/5\) 的不同素因子数为 \(O(L/\ell)\)。由 [r14reuse 式 (5)](r14reuse.md)，达到式 (1) 门槛的超预算标签都落在 \((\sqrt N,C_\rho\sqrt N]\)，其频数均为 \(O(M)\)。这些标签的每个真因子都不超过 \(\sqrt N\)，所以截断 Möbius 权 \(w_e=\mu(e)\)（仅限合法列）的响应绝对值在这些标签上等于 1，在非空可买标签上等于 0。一维上界筛给该区间内不含 \(\le L/5\) 素因子的整数至多 \(O_\rho(\sqrt N/\ell)\) 个，故
\[
       \mathcal E_z(\rho\,\tfrac23 M)\ll_\rho H/\ell .
\]
该上界逐中心成立，不需要 \(\mathcal G\)。取 \(\prod_{p\le\log(2X)/5}p\) 的倍数，则 \([X,2X]\) 中至少有 \(X^{4/5-o(1)}\) 个这样的中心，由素数定理可知。取小的 \(\varepsilon\) 后仍有大量中心同时满足条件下界。两端目前没有配平。以上结果不覆盖所有合格中心，且标题中的 GCD 二次矩只控制特定一族对偶证书。

