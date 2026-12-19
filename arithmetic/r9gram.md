# 共同下筛和边界列的单独估计

## 1　所有系数无界时越过四分之一次方

固定正整数 \(K\)。存在 \(\kappa\in(0,10^{-6})\) 和常数 \(c,\epsilon>0\)，对每个充分大的偶数 \(N\) 有下述结论。沿用 r9mixed.md 的中央窗口、合法权重、活跃能量 \(E\)、\(H=N^2/(\varphi(N)\log^2N)\)。令
\[
 a=1/4-3\kappa,\qquad b=1/4+\kappa,\qquad
 \eta=\kappa^2,\quad Y=N^\eta .
\]
称素因子全大于 \(Y\) 的数为粗糙数，包含 1。记 \(\omega(d)\) 为不同素因子数，定义
\[
 \mathcal B=
 \{d\text{ 合法且粗糙}:(d,N)=1,\ |w_d|\ge\epsilon,\
 d>N^b\ \text{或}\ (N^a<d\le N^b,\ \omega(d)>K)\}.
\]
其中“或”只连接末尾两个关于大小和次数的条件。则
\[
             \frac EH+\sum_{d\in\mathcal B}\frac1d\ \ge\ c. \tag{1}
\]
特别地，如果全部列 \(d\le N^b\)，而 \(N^a<d\le N^b\) 中的粗糙列满足 \(\omega(d)\le K\)，则每个充分大的偶数上都有 \(E\ge cH\)。较短列允许任意次数，所有系数均为任意实数。边界列不需要具有某种三段式分解。本结论不使用局部 GRH，不要求缺失素数配对。

由 (1)，若 \(E<2\)，则有至少 \((c/4)N^b\) 个上述长列，或者至少 \((c/4)N^a\) 个含超过 \(K\) 个不同素因子的上述边界列。常数及起点可以依赖 \(K\)，不能令 \(K\) 随 \(N\) 增长。此结论没有排除全部合法权重。

## 2　为什么要在展开平方以前下筛

逐项近似真实粗糙计数再求实二次型时，粗糙筛的相对误差还要乘最坏的系数恢复常数。这个常数可随 \(1/\eta\) 指数增长。本证明先对完整非负平方乘**同一**带符号下筛，再展开。远离边界的主项乘一个公共标量。剩下无法估计的项一定是两个边界列的交互，故只对它们使用 \(K\) 次限制。

令 \(P\) 为窗口素数个数，\(n=N-p\)，\(V_N,X=P V_N\) 如 r9major.md。特别地 \(X\asymp H/\eta\)。对与 \(N\) 互素的粗糙平方自由整数取
\(g_d=1/\varphi(d),\ h_d=\prod_{\ell\mid d}1/(\ell-2)\)。
置 \(k=\lceil1/\eta\rceil\)，所有出现的不超过 \(N\) 的粗糙整数至多有 \(k\) 个素因子，故 \(g_d,h_d=(1+o(1))/d\) 一致成立，且
\[
       \sum_{d\le N} g_d\le\sum_{d\le N} h_d\le G_0=C/\eta.
\]
这里及以下所有此类求和均限于与 \(N\) 互素的粗糙平方自由数。记
\[
 C_-(m)=\sum_{p:\ m\mid n} V^-(n),\qquad
 C_R(m)=\sum_{p:\ m\mid n}\mathbf1_{n\text{ 粗糙}}.
\]
由 r9major.md 的公共下筛和 r8mixed.md 第 8 节的初等上筛，对任意 \(m\le N^{.76}\)，
\[
  \sum_{p:\ m\mid n}|V^-(n)|+ C_R(m) \le C X g_m . \tag{2}
\]
这里 \(C\) 为绝对常数，也可把 r9major.md 的 \(V^+\) 直接代入同一上界。该文构造的 \(V^-\) 使用与 \(N\) 有公因子的模数时，这些模数在真实素数行和乘积模型中的贡献均为零。

令 \(\lambda=\mathbb E V^-/V_N\)，对充分小的 \(\kappa\) 有 \(3/4\le\lambda\le1\)。由 [Bombieri–Vinogradov 定理](https://ford126.web.illinois.edu/sieve2023.pdf#page=35)，
\[
       \sum_{m\le N^{1/2-2\kappa}} |C_-(m)-\lambda Xg_m|=o(X).
       \tag{3}
\]
因为下筛支撑至多 \(N^\kappa\)，与 \(m\) 相乘仍在 \(N^{1/2-\kappa}\) 内，且小素数因子和粗糙部分唯一分开，展开后每个模数只有一份误差。这里没有把负数当作非负权重。

## 3　把不受控的相互作用限制在一个薄层

只取 \(d\le N^b\) 的列且 \(d>N^a\) 时要求 \(\omega(d)\le K\)，任取其粗糙子族 \(\mathcal D\)。记 \(\mathcal F=\{d\in\mathcal D:d>N^a\}\)，\(B=1+\log(1/\eta)\)。若 \([d,e]>N^{1/2-2\kappa}\)，则 \(d,e\in\mathcal F\)，且
\(e/(d,e)>N^a\)。这里方括号为最小公倍数。对固定 \(d\in\mathcal F\)，分解 \(e=s r\)，\(s=(d,e)\)。因 \(s\mid d\) 且 \((r,d)=1\)，得
\[
 \sum_{\substack{e\in\mathcal D\\[d,e]>N^{1/2-2\kappa}}} g_{[d,e]}
 \le 2^K g_d\sum_{\substack{N^a<r\le N^b\\\omega(r)\le K}}g_r
 \ll_K \kappa B^{K-1}g_d .\tag{4}
\]
给定 \(r\)，取其最大素因子 \(\ell>N^{a/K}\)。其余至多 \(K-1\) 个因子按倒数求和为 \(O_K(B^{K-1})\)。固定其余部分时，\(\log_N\ell\) 在宽度至多 \(4\kappa\) 的区间内，且下端至少 \(a/K\)。Mertens 公式一致地给 \(O_K(\kappa)\)，只需 \(N\) 对固定参数充分大。

令 \(F=\sum_{d\in\mathcal D}v_d x_d\)，其中 \(x_d\) 为素因子指标之积。在独立模型中 \(\mathbb E x_d=g_d\)。记 \(Q=\mathbb E F^2\)。按 r8mixed.md 第 8.4 节的正交展开，
\[
 y_r=\sum_{r\mid d}g_dv_d,\quad Q=\sum_r y_r^2/h_r,\quad
 g_d v_d=\sum_{d\mid r}\mu(r/d)y_r .
\]
最后两式只在实际列的因子上求和。故
\[
 \sum_{d\in\mathcal D}g_d v_d^2\le 2^{k+1}G_0 Q,\qquad
 \sum_{d\in\mathcal F}g_d v_d^2\ll_K B^K Q. \tag{5}
\]
第二式是关键改进。若 \(d\in\mathcal F\)，则 \(r\) 是某个边界列的因子，且 \(d\mid r\)，所以 \(\omega(r)\le K\)。由 Mertens 公式，
\(\sum_{r:d\mid r}h_r\ll_K B^K h_d\)，每个 \(r\) 在外层至多出现 \(2^K\) 次。逐个 \(d\) 用柯西再求和即得。由 (2)、(4)、(5) 和 \(2|v_dv_e|\le v_d^2+v_e^2\)，模数超出 (3) 范围的全部二次误差，即使不使用任何相消，也至多
\[
               O_K(\kappa B^{2K-1}) Q
               \quad\text{（已经除以 }X\text{）}. \tag{6}
\]
因 \(\eta=\kappa^2\)，对每个固定 \(K\) 此量可小于 \(Q/8\)。

## 4　标记与删行

先固定足够小的 \(\kappa\)，再固定更小的 \(\alpha>0\)。反设 (1) 不成立。沿一列反例可取 \(N\to\infty\)，\(E=o(H)\)，阈值 \(\epsilon_N\to0\) 而 \(\mathcal B\) 的总 \(g\) 质量为 \(o(1)\)。取 \(\mathcal D\) 为第 3 节允许的全部合法粗糙列，包括 1。

取 r9mixed.md 第 4 节的辅助函数 \(U=\sum_{e\in\mathcal V} u_e x_e\)。三段指数为 \([.04485,.04499],[.06785,.06799],[.13732,.13734]\)，\(\mathcal V\) 为三素数积的一切因子。所有这些模数均粗糙。\(U=1\) 在空标签行上，所有实际行上 \(|U|=O(1)\)，系数 \(|u_e|=O(1)\)。每个三素数积至少为 \(N^{.25002}>N^b\)，故
\(\sum_e u_e g_{[d,e]}=0\) 对每个 \(d\in\mathcal D\) 成立。只对 \(U\) 的交叉项使用 r9mixed.md 第 7.2 节 (12) 的第二组。由 [Maynard 定理 1.2](https://arxiv.org/pdf/2006.08250#page=3)，在额外乘入至多 \(N^{.00001}\) 的小筛模数之后，第一段分配上界仍为 \(N^{.250001+.13734+.00001}<N^{.3875}\)。可取
\[
 \delta=\exp[-c_1\eta^{-1}\log(1/\eta)]
\]
且 \(c_1>0\) 与 \(\kappa\) 无关。这里不对 \(\mathcal D\) 内部的列对使用这个小筛，避免引入依赖边界宽度的 \(c_1\)。

初始标记以下整数。
* \(\mathcal B\) 的全部模数。
* (3) 范围中 \(|C_-(m)/X-\lambda g_m|>\alpha g_m\) 的模数。
* \(m=[d,e]\)，\(d\in\mathcal D,e\in\mathcal V\) 中 \(|C_R(m)/X-g_m|>\delta g_m\) 的模数。

其总 \(g\) 质量为 \(o(1)\)，且每个至多 \(N^{.50033}\)。从 \(k-1\) 个素因子到 0 个素因子逐层向下标记。如果已标记真倍数的总 \(g\) 质量大于 \(\alpha g_s\)，则标记 \(s\)。每轮新增总质量最多为原总质量的 \(2^k/\alpha\) 倍。最终标记集 \(\mathcal M\) 的质量仍为 \(o(1)\)，故 1 未标记。删去命中任一标记的所有素数行，余下的行集记为 \(R\)。注意这里 \(R\) **尚未**取粗糙限制。由 (2) 删去的粗糙行数为 \(o(X)\)。列取 \(\mathcal D'\) 为 \(\mathcal D\) 中没有标记因子的部分。每个 \(d\in\mathcal D'\) 上，删行损失有界如下。
\[
 \sum_{p\notin R:\ d\mid n}\left(|V^-(n)|+\mathbf1_{n\text{ 粗糙}}\right)
 \le C X\sum_{u\in\mathcal M}g_{[u,d]}
 \le C X 2^k\alpha g_d .\tag{7}
\]
左侧只计原窗口素数。因为 \([u,d]\le N^{.50033+b}<N^{.76}\)，可使用 (2)。按 \(s=(u,d)\mid d\) 分组，\(s\) 未标记且 \(s<u\)，再用 \(g_{[u,d]}=g_dg_u/g_s\) 即得。

设 \(K^-_{de}\) 为 \(C_-([d,e])/X\) 限于 \(R\)，\(K^R_{de}\) 同样来自 \(C_R\)。下面的两式对每个 \(d\in\mathcal D'\) 成立。
\[
 \begin{split}
 \sum_{\substack{e\in\mathcal D'\\[d,e]\le N^{1/2-2\kappa}}}
 |K^-_{de}-\lambda g_{[d,e]}|&\le L_0\alpha g_d,\\
 \sum_{e\in\mathcal V}|K^R_{de}-g_{[d,e]}|&\le L_0(\delta+\alpha)g_d,
 \qquad L_0=C\,4^k(1+G_0).
 \end{split}\tag{8}
\]
对未标记的交互项先用初始标记阈值，按 \(e\) 的最大公因子分组给 \(\sum_e g_{[d,e]}\le 2^kG_0g_d\)。已标记的交互项在 \(R\) 上无命中，每个模数对应至多 \(2^k\) 个 \(e\)，且该模数是 \(d\) 的已标记真倍数。对未标记项的删行误差用 (7) 乘 \(2^k\)，这是任一整数 \(n\le N\) 所拥有的粗糙平方自由因子数上界，不要求 \(n\) 本身粗糙。

## 5　无界系数、空标签和最终矛盾

令 \(F\) 取 \(\mathcal D'\) 上的原系数 \(v_d=w_d\)，模型均方 \(Q\) 同前。由 (8) 第一行及 (5) 第一式，取足够小的 \(\alpha\)，已控制部分的二次误差至多 \(Q/8\)。其余交互项由 (6) 估计，即使限于删行之后仍适用 (2)。因下筛是对非负平方使用的，得到
\[
 \frac1X\sum_{\substack{p\in R\\n\text{ 粗糙}}}F_p^2
 \ge \frac1X\sum_{p\in R} V^-(n)F_p^2
 \ge \lambda Q-Q/8-Q/8\ge Q/2 .\tag{9}
\]
空标签行 \(F_p=1\)。粗糙且活跃的保留行上，\(F_p\) 与原响应之差至多 \(2^k\epsilon_N\)。因为被删掉的显著列全都无法命中，未过阈值的列每行至多有 \(2^k\) 个。由 (2) 与反设，这些保留的粗糙活跃行上 \(\sum F_p^2=o(X)\)。从而 \(Q=O(1)\)，常数绝对。

另一方面，(5) 与柯西给 \(\sum_d g_d|v_d|\le 2^{(k+1)/2}G_0\sqrt{Q}\)。由 (8) 第二行与乘积模型的零均值，
\[
 \left|X^{-1}\sum_{\substack{p\in R\\n\text{ 粗糙}}}U(p)F_p\right|
 \le C L_0(\delta+\alpha)2^{(k+1)/2}G_0\sqrt Q . \tag{10}
\]
所有空标签行都是粗糙行。记保留的空标签行数为 \(Z\)，则 (10) 左侧为 \(Z/X+o(1)\)，而 (9) 给 \(Z/X+o(1)\ge Q/2\)。模型原点取值 \(F(0)=1\)，由正交展开的 \(\sum h_r\le G_0\) 得 \(Q\ge1/G_0\)。先把 \(\kappa\) 选得足够小，使 (6) 成立，并令 (10) 中乘 \(\delta\) 的部分小于 \(1/(8G_0)\)。可行性来自 \(\delta\) 的衰减快于任意固定 \(e^{-C/\eta}\)。再取足够小的 \(\alpha\) 使另半也小于 \(1/(8G_0)\) 且 (9) 成立。矛盾证明 (1)。

该证法不依赖 r9mixed.md 的两层 Buchstab 正增益，只需其中独立的三带辅助函数及其交叉项估计。属纸面证明，未将解析定理作为 Lean 新公理。

## 6　加强到仅限制一段小素数的用量

上面的 \(K\) 可只对很小一段素数计数。以下把区间比值记作 \(A\)，与标签符号区分。取 r9major.md 第 5 节所用的一个足够大绝对常数 \(T\)，改取
\[
 \eta=\kappa/T,\qquad
 J=(N^{\kappa/T},N^{A\kappa}],\qquad
 \omega_J(d)=\#\{\ell\mid d:\ell\text{ 为素数},\ell\in J\}.
\]
给定任意 \(0<\theta<1\)，对所有充分大的固定 \(A>4\)，令 \(K=\lfloor\theta\log A\rfloor\)。再取任一充分小的固定 \(\kappa>0\)（包括 \(A\kappa<.01\)）。则 (1) 仍然成立，只把 \(\omega(d)>K\) 改为 \(\omega_J(d)>K\)，粗糙性的下界随 \(\eta\) 改变。\(c,\epsilon\) 允许依赖已选参数。其他素因子的个数无需另设任何限制。

**局部反演。** 当 \(d>N^a\) 且 \(d\mid r\)，若 \(r\) 为某个保留列的因子，则 \(r/d\le N^{4\kappa}\)。后者只有 \(J\) 内的素因子，个数至多 \(4T\)。因此固定 \(r\) 对应的 \(d\) 个数至多
\[
    L_K=\sum_{0\le j\le\lfloor4T\rfloor}{K\choose j}
      \ll_T(1+K)^{4T}.
\]
又 \(\sum_{d\mid r}h_r\ll T h_d\)，这里是固定 \(d\) 对延伸 \(r\) 求和，用 \((Y,N^{4\kappa}]\) 内欧拉乘积。故 (5) 的第二式改为 \(O_T(L_K)Q\)。

**薄层求和。** 同理，未控制的交互中 \(s=(d,e)<N^{4\kappa}\)，固定 \(d\) 后至多 \(L_K\) 个选择。设
\[
 W=\sum_{N^a<r\le N^b,\ \omega_J(r)\le K}g_r .
\]
对数加权，指定每个 \(r\) 中的一个素因子 \(\ell\)，再按 \(u=r/\ell\) 求和。由 \(\log_N r\ge a\) 及非负性，
\[
 aW\le
 \sum_{\substack{u\le N^b\\\omega_J(u)\le K}}g_u
 \sum_{\substack{N^a/u<\ell\le N^b/u\\\ell>Y,\ \ell\nmid N}}
             \frac{\log\ell}{(\ell-1)\log N}.
\]
内和至多 \(4\kappa+o(1)\)，来自 \(\sum_{\ell\le x}(\log\ell)/(\ell-1)=\log x+O(1)\) 在指数区间两端相减。区间下端取与 \(Y\) 的较大者，若区间空则和为零。外和使用 \(1_{\omega_J(u)\le K}\le\theta^{\omega_J(u)-K}\) 和欧拉乘积，得
\[
 \sum_{\substack{u\le N^b\\\omega_J(u)\le K}}g_u
 \ll\theta^{-K}(AT)^\theta/(A\kappa).
\]
因为 \(J\) 内的素数倒数和为 \(\log(AT)+o(1)\)，\(N^{A\kappa}\) 到 \(N\) 的欧拉乘积至多常数乘 \(1/(A\kappa)\)。代入 \(K\) 得 \(W\ll_T A^{\theta-1-\theta\log\theta}\)。所有 Mertens 余项只要求在固定参数后趋零，常数可对 \(\theta\in[1/2,1]\) 一致。

式 (6) 的误差倍率改为
\[
        O_T\!\left((1+K)^{8T}
             A^{-(1-\theta+\theta\log\theta)}\right). \tag{11}
\]
对 \(0<\theta<1\) 指数 \(1-\theta+\theta\log\theta>0\)。先取 \(A\) 充分大，再取 \(\kappa\) 充分小，误差可小于 \(1/8\)。随后按第 4、5 节选择其余参数。注意 (3) 的主项不需随 \(\eta\) 无限接近 1，只要同一个 \(\lambda\ge3/4\) 即已足够。交叉项仍用独立选择的小筛，它的指数余量为绝对常数。

还有一个定量选择。令
\[
 K=\left\lfloor\log A-D_0\sqrt{\log A\log\log A}\right\rfloor,
 \qquad D_0^2/2>8T+2 .
\]
取 \(\theta=1-D_0\sqrt{\log\log A/\log A}\)，对大 \(A\) 有 \(1/2<\theta<1\)。由 \(1-\theta+\theta\log\theta\ge(1-\theta)^2/2\)，(11) 至少节省两次对数幂。这给出对低能量的下述限制。对每一组固定参数，除非已有大量 \(d>N^b\) 的显著长列，否则必须有大量位于 \(N^a<d\le N^b\) 的显著列，各自使用接近 \(\log A\) 个 \(J\) 内的**不同**素数。该结论迫使乘积预算与低次关系同时出现，仍未排除这些高次列。

## 7　形式化范围

BoundaryGram.lean 的 restrict、control、common_lower 在有限指标集上证明把受控误差与边界误差分开、合并两次矩阵估计并将公共下筛用于平方。active_lower 进一步从辅助检验的相关上界与均方上界中扣除空标签行。ForceEnvelope.lean 核验分组下筛的有限代数不等式。素数分布、异常模数标记、渐近选择、正交反演的应用及 (11) 的完整解析推导仍为手写证明。
