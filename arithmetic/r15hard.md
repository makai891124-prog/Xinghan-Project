# 第十五轮　从单个非零终点到素数对的共同平移

本轮只采用真素数。结论分为两部分。单终点时任意无向接通都能在原高度换为只有一个峰的路径，并能逐峰判定哪些孩子真正不合流。对不假设终点个数的真图，给出另一条通向全图连通的充分条件。它允许每个困难点只找到一次短距离的接续，也允许复用该点的已有分拆。下文尚未证明所有困难点都有这种接续。

## 1　真图、终点与三种状态

令 $x\to y$ 表示 $x\ge y+3$ 且 $x-y,x+y$ 都为素数，另补 $1,2\to0$。以 $x\Downarrow y$ 表示沿下降边走零步或多步。记 $G(x)$ 为 $x\Downarrow0$，$C_B(x)$ 为在 $[0,B]$ 中无向可达零，$C(x)$ 为存在某个 B 使 $C_B(x)$。对 $x>2$，$2x$ 的无序分拆逐一对应于孩子。每一条下降路都可延长至某个终点。零以外的终点恰好是 $m>2$ 且 $2m$ 没有素数分拆的那些 m。

本节和下一节假设只有一个非零终点 m，记为 Solo。这个假设尚无实例。每个 x 恰有以下三种状态之一。

| 状态 | 可降到零 | 可降到 m |
|---|---|---|
| A | 是 | 否 |
| B | 否 | 是 |
| D | 是 | 是 |

表中的 B 只作状态名，带下标的 $C_B$ 中 B 仍表示高度。两点有共同下降后继，当且仅当能共同降到零，或共同降到 m。正向只需从共同后继接着走到某个终点。

由此得到对任意高度的**逐峰判据**。一个峰 r 局部不合流，当且仅当它同时有一个 A 孩子和一个 B 孩子。一个 D 孩子与任何其他孩子都可以汇合。因此只看到一名可降零孩子和一名不可降零孩子，仍可能无法断定该峰本身失败。再者
$$
 x\text{ 属于 D}\iff \exists r,\quad x\Downarrow r\quad\text{且 r 局部不合流}.       \tag{1}
$$
向左可直接拼接下降路。向右，从 x 的 D 类后继中选高度最小的 r。由于两个终点不同，从 r 出发的两条路都有第一步。第一步的孩子都严格低于 r，不能再是 D，所以一定分别属于 A 和 B。

## 2　无向绕路可以在原高度替换

仍假设 Solo。对每个 B，
$$
 C_B(m)\ \iff\ \exists r\le B,\quad G(r)\ \land\ r\Downarrow m .                  \tag{2}
$$
取从零至 m 的无向路径，找到第一次从能降零到不能降零的那条边。它只可能沿下降方向走，因为一个有可降零孩子的父点本身也能降零。该边的终点能降至 m，故起点就是所需的 r。逆向沿 r 的两条下降路即可，最大高度没有增加。两条路若还相交，可改取更低的共同点作为峰。

一旦 $C_B(m)$ 成立，$[0,B]$ 的全体顶点就都无向可达。结合 (1)，在 Solo 条件下，
$$
 \forall x,\ C(x)\quad\iff\quad\exists r,\ r\text{ 局部不合流}.
$$
由 [HardBridge.lean](lean/HardBridge.lean) 的 rigidity_iff_reach，左边等价于冻结题中的整值函数唯一性。故此时冻结的双向等价命题成立当且仅当 **m 无向不可达**。如果反过来可以在 Solo 下证明 m 无向可达，则要排除这种反例，还必须排除 Solo 本身。不能仅从存在无向通路直接推出它们对应的两个孩子合流。

## 3　用所有尚未接上的高度计数

从本节起先不假设 Solo。复用[第十四轮](r14hard.md)的有限集合
$$
 U(B)=\{0\le x\le B:\neg G(x)\}, \qquad
 T(B)=\{0\le x\le B:d(x)\le |U(x-1)|\},
$$
其中 $d(x)$ 为孩子数，零处以自然数截断。$U(B)\subseteq T(B)$ 无条件成立。常数与阈值只在第五节的幂估计中出现。

**先看直接上升。** 记
$$
 Q(x)=\min\{q\ge3:q,\ 2x+q\text{ 均为素数}\}
$$
空集最小值规定为无穷。对 $x>2$，$x+Q(x)$ 就是首个父点的高度。固定 $m\le B$，若不存在 $r\le B$ 同时降至零与 m，则
$$
 B+1-m\le
 \sum_{\substack{x\in U(B)\\x\Downarrow m}}\min(Q(x),B+1-x).                 \tag{3}
$$
对每个整数高度 $m\le b\le B$，选不超过 b 且能降到 m 的最大点 x，至少 m 自身可选。x 不能降零，且 $x+Q(x)>b$，否则有更大候选。每个 x 能负责的高度数至多为相应的求和项。这里完全不用无向路径的大小或数量。

若右侧小于 $B+1-m$，就能在该高度内直接接通两个目标。这个结论允许若干顶点的第一对素数很远，只要合计没有覆盖全部高度。

## 4　平移已有分拆，进一步缩短等待

允许接续的高点 r 满足
$$
 r>x,\qquad\exists y,\quad x\Downarrow y,\quad r\to y .
$$
令 $J(x)$ 是最小的正增量 $r-x$，没有则记无穷。对 $x>2$ 这是一项具体的素数测试。存在增量 t 当且仅当 $t>0$，且某个 $y$ 满足
$$
 x\Downarrow y,\qquad x-y+t\ge3,\qquad
 x-y+t,\ x+y+t\quad\text{均为素数}.                                    \tag{4}
$$
取 $y=x$ 给原来的直接测试，因此 $J(x)\le Q(x)$。取 $x\to y$ 即可把任意已有分拆 $2x=p+q$ 平移成 $p+t,q+t$。这些原素数都是奇素数，这时 t 必须为偶数。若 x 是正终点，两种最短增量完全相同。

真例为 $x=121$，$242=239+3$，同时 $246=241+5$。于是 $121\to118\leftarrow123$，因此若只允许复用一步分拆，最小增量为 2，增量 1 被奇偶排除。但 (4) 允许多步。实际有 $121\to118\to9\leftarrow122$，后两对素数是 $(109,127)$ 和 $(113,131)$，所以 **$J(121)=1$**。反观直接向上，$242+q$ 对 $q=3,5,7,11,13,17,19,23$ 分别是 $245,247,249,253,255,259,261,265$，都是合数，$242+29=271$ 为素数，故 $Q(121)=29$。[RelayExample.lean](lean/RelayExample.lean) 已机检两条路径以及最短直接增量。这个例子验证三种价格确实不同，没有声称 121 属于困难点。

现在设 $V_B=\{x\le B:\neg C_B(x)\}$，有 $V_B\subseteq U(B)$。如果 $m\le B$ 且 $m\in V_B$，则
$$
 B+1-m
 \le\sum_{x\in V_B}\min(J(x),B+1-x)
 \le\sum_{x\in U(B)}\min(J(x),B+1-x).                                  \tag{5}
$$
证明与 (3) 有一个区别。每个 $b\in[m,B]$ 取 $x\in V_B\cap[0,b]$ 中最大者。若接续点 $r\le b$，则 $r>x$ 迫使 $C_B(r)$。再由 $r\to y$ 以及 $x\Downarrow y$ 得到 $C_B(x)$，矛盾。这里所有高度一律以同一个最终上限 B 判定可达性。

具体而言，给任意自然数 $k$，只要
$$
                      k |T(B)| < B+1-m,                                \tag{6}
$$
而 $C_B(m)$ 不成立，就有某个 $x\in V_B$ 同时阻塞 (4) 中所有 $1\le t\le k$、所有后继 y 的选择。尤其是原点 x 没有直接短父边，并且 $2x$ 的每一组分拆都无法在这个宽度内同时平移成真素数。这个判据是有限的，无须知道任何幂界的隐常数。

## 5　上冲的幂界与单次接续的充分条件

这里显式使用[第十四轮第 2 节](r14hard.md)的两个解析输入 Plenty 与 FewBound。后者对应 [DoubleSieve.lean 中的低分拆数量定理](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/main/lean/Goldbach/Unconditional/DoubleSieve.lean)。所用估计为对每个 $\theta>83/641$，存在 $K_\theta>0$ 使
$$
                           |T(B)|\le K_\theta B^\theta\quad(B\ge1).       \tag{7}
$$
真实图的前四节无需 (7)。本节的外部数论输入没有在本地重新验证。

固定 $0\le\beta<558/641$。若有常数 $C>0$，每个不能降零的 x 都满足
$$
                                J(x)\le Cx^\beta,                        \tag{8}
$$
则全图无向可达。事实上，选 $83/641<\theta<1-\beta$，取 $D=C K_\theta$。对所有 $B\ge1$，
$$
                 m+DB^{\theta+\beta}\le B\quad\Longrightarrow\quad C_B(m).
$$
否则由 (5) 和 (7) 得到 $B+1-m\le DB^{\theta+\beta}$，矛盾。可以取 $B=m+O(m^{\theta+\beta})$，例如充分大 m 时取 $B=m+\lceil D(2m)^{\theta+\beta}\rceil$。小 m 只需取充分大的 B。若把 (8) 的 J 换成 Q，则 (3) 进一步保证在同一高度内有共同上源。

较容易陈述的充分条件是在整个 $T$ 名单中对 $x>2$ 验证 (8)。也可直接用第十四轮 bad_scan 给出的低分拆数量条件，在充分大 x 上只检查
$$
 R(2x)<2x/(768000\log^2(2x)),
$$
其中 R 数有序分拆，剩余有限前缀仍须另有接续或可达证据。允许放弃统一上界 (8)，直接设 (5) 右端沿一列无界 B 小于 $(1-\delta)B$，其中 $\delta>0$ 固定，也足以推出全图无向可达。

这项条件与第十四轮的固定差大量供给条件有不同的量词。这里只要求每个被检验的点有一次接续，允许目标由不同路径复用；检验对象扩大到不能下降至零的非终点，要求接续距离有控制。两种条件之间没有在此证明蕴含关系。

## 6　单终点下，若原双向等价成立，会迫使何种算术缺口

设 Solo、(7) 以及冻结双向等价命题均成立。由第二节 m 无向不可达。若 m 连一个父点都没有，则 $2m$ 既无素数和表示，也无素数差表示。否则任取一个真父点 $r\to m$。则对每个 $0\le\beta<558/641$、每个 $C>0$ 都有某个 x 同时满足
$$
      x\ge r,\qquad 2x\text{ 有真素数分拆},\qquad
      \neg G(x),\qquad x\Downarrow m,\qquad J(x)> Cx^\beta.              \tag{9}
$$
证明是把 (8) 中的 C 改成 $C+r$ 再取逆否。找到的 x 若小于 r，可经同一个 m 在高度 r 接续，增量 $r-x$ 不会超过 $(C+r)x^\beta$。于是 $x\ge r>m$，由 Solo 保证 $2x$ 确有分拆。这里 $J(x)$ 可以为无穷。

若 $2m$ 有无穷多种素数差表示，则 (9) 中的 x 可以任意大。于是为排除这条分支，只须对充分大的**可分拆困难点**证明某一组分拆可以作短平移，或用 (4) 中更低的 y。这个改写没有要求把任一具体的缺分拆中心直接变成两个素数之和。不过无穷多种素数差表示本身也是未解决的固定差输入，不能由已有一个父点推断。

### 对奇偶障碍的一项定量检查

取 $\beta=43/50=0.86$、$C=1$。若有任意大的 (9) 见证 x，则对每个这样的充分大 x，令 $H=x^{.86}$，至少有 $\gg H/\log^2 x$ 枚不同素数 $p\in[H/2,H]$ 同时满足以下各项。

* $x-p$ 和 $x+p$ 在真图均能下降至零。
* $2x-p$、$2x+p$ 都是合数。
* $2x+p$ 无平方因子，且只有二、三或四枚素因子，每枚均不小于 $x^{.21}$。

证明沿用[第十二轮第二节](r12hard.md)的移位下筛，重新核对缩短区间后的参数。对 $p+2x$ 筛去小于 $x^{.21}$ 的因子，水平取 $x^{.425}$，筛比 $.425/.21$ 严格处于 $(2,3)$。整除 $2x$ 的小素数不会命中，其余小素数各禁一个既约剩余类，维数一筛积一致地 $\gg1/\log x$。由 [Bombieri–Vinogradov 的最大剩余类版本](https://arxiv.org/pdf/2006.07088#page=1) 可用这一水平，因为 $.425<.86/2$。由 [Suzuki 定理 14.8 的线性下筛](https://www.suzuyu1729.com/notes/NagoyaSeminar2022/RosserIwaniec.pdf#page=98) 得到 $\gg H/\log^2 x$ 个候选。含平方因子的个数至多
$$
 \sum_{x^{.21}\le d\le\sqrt{3x}}(H/d^2+1)
 \ll Hx^{-.21}+\sqrt x=o(H/\log^2 x).
$$
由 (7) 取 $\theta=.14$，不满足两侧都能降零的候选仅 $O(x^{.14})$ 个。$2x+p$ 若为素数则 $Q(x)\le p\le H$，与 (9) 矛盾。$2x-p$ 若为素数则 $x\to x-p$，与 x 不能降零矛盾。最后 $(x^{.21})^5>3x$ 对充分大 x 成立。

因此仅检验所有小素因子和平方因子并不能直接生成真实接续。即使获得某个负 Möbius 符号，筛后还必须处理三因子的可能。这里证的是条件性的大批合数候选，没有断言这三种因子数各自都大量出现。

## 7　Lean 4 核验范围

目录 [r15hardlib](lean/) 中的五个模块使用 Lean 4.36.0，关闭 autoImplicit 和 relaxedAutoImplicit，均已生成本地 .olean，命名空间为 Xinghan.GapLift。

| 文件 | 已检查的内容 |
|---|---|
| [WaitCover.lean](lean/WaitCover.lean) | delay_iff、cover、lower、short_path、obstruction 给出直接素数对的高度覆盖、代价界及有限缺口。 |
| [WaitPower.lean](lean/WaitPower.lean) | real_cost、budget、all_meet、full、cutoff 处理首个真父点的幂界与任意 m 的共同上源。 |
| [SoloTerminal.lean](lean/SoloTerminal.lean) | common、local_iff、sources、replace、prefix、full_iff、rigidity 给出三状态判据、路径替换和单终点情形的原题逻辑。 |
| [ShiftRelay.lean](lean/ShiftRelay.lean) | terminal、price、translate、lag_cover、lag_lower、witness、relay_budget、relay_full 验证平移及接续的有限和幂次判据。 |
| [ShiftHoles.lean](lean/ShiftHoles.lean) | direct_block、simultaneous、necessary、Solo.bridge、Solo.gap、Solo.high 验证所有分拆同时被阻塞的必要条件和 (9)。 |

五项代表性定理 Solo.high、Solo.local_iff、Solo.replace、relay_full、all_meet 的公理检查均只列出 propext、Classical.choice、Quot.sound。Plenty 与 FewBound 在使用处保留为显式假设。第六节最后的线性筛估计是纸笔推导。

仍未证明 (8)，也未从单终点与无向可达推出矛盾。最直接的待解问题是在已知有一组真实分拆、但所有孩子均不能降零的情形，能否保证至少一次 (4) 的成功。当前结论没有封闭官方题目。



