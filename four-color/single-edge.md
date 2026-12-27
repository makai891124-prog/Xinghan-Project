# 只翻一条 BC 边，两个方向的回返能否同时成立？

[多入口的后续证明](many-entrances.md)已对任意大小的控制分量给出分块整数守恒。

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [推演总览](two-halvings.md) · [两端整数传递](integer-shore.md) · [跨组边](cross-forest.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean) · [声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv)

**不能。** 在下述三块反设中，负责选择下一块的自由 BC 分量至少有三个不同的物理顶点。即使一条边的两侧有任意多的三角面，面可以重复、反向抵消，两个方向的十步回返也不能同时只翻这条边。

这里“只翻这条边”指**改变这个控制位只交换这一对顶点的 B、C**。经过十步时其他自由位可以同时变化。并未规定十步回返的全部改动只有两点。

证明的两条线索都落在**同一条邻边**上。

- 由总环量 2，在一侧必有一条邻边净次数非零，并能在第一帧和第七帧分别找到同读的实现。见 [`Sole.witness_edge`](Lean/ThirteenPulseExclude.lean#L51)。
- 凡能同时给出这两种见证的邻边，转到另一侧再核对两个时刻的读数，净次数必须为零。见 [`Coherent.count_zero`](Lean/ThirteenPulseZero.lean#L70)。

矛盾见 [`Sole.impossible`](Lean/ThirteenPulseExclude.lean#L73)。这把[六邻点情形](fan-contradiction.md)中“逐个位置读”的方法换成了任意有向面表上的整数等式，不设接触面数上限，也不用邻点沿面连通条件。

## 一　把量词写在顶点上

固定五圈，删除轮心后按同一边界读数取全部合法实现。依 AD 和 BC 分组，恰有三张分组图。采用项目的禁子式平面性、有限支撑、有向三角面表和三角形生成闭走条件。反设没有五邻点双重复用。[十五步出口](fifteen.md)和[跨组边取等](cross-forest.md)已经给出大块 $P$、小块 $Q,R$ 和决定去向的自由 BC 位。两批过程为

$$
P_{\iota\eta}\ \to\ Q_\eta\ \to\ P_{\kappa\eta},
\qquad
P_{\iota'\xi}\ \to\ R_\xi\ \to\ P_{\kappa'\xi}.
$$

一个箭头走五步。时间编号从 0 开始。先假设该位只有 $u,z$ 两个点。第一批出发时 $u$ 为 B，$z$ 为 C。第二批对调。沿用[前篇](integer-shore.md)的记号，$\Phi_u(a,d)$ 是有向面 $(u,a,d)$ 的正向次数减反向次数。循环换起点算同一取向。

令 $H_u(r,s,n)$ 表示有邻边 $ad$，两点在大块初色分别恒为 A、D，$\Phi_u(a,d)=n$，并有下表的见证。

| 时刻 | 同一行内的比较 | 正号 | 负号 |
|---|---|---|---|
| 1 | $a,z$ 同读 | 都为 A | 都为 D |
| 7 | $d,z$ 同读 | 都为 A | 都为 B |

两次可取不同的 $\eta$。若 $n\ne0$，由[整数传递定理](Lean/ThirteenStreamResult.lean#L61)有

$$
H_u(r,s,n)\iff H_z(\bar r,\bar s,-n).
$$

符号取反时，另一端用第二批记录。删去含 $z$ 的邻边不影响这里的净次数，见 [`Sole.outer_flow`](Lean/ThirteenPulseUnique.lean#L74)。

## 二　把总环量 2 收到一个点周围

第一批中，能承接非零环量的点必须在控制分量上并且出发为 B。因此只有 $u$。它在每个 $\eta$ 上都读到 $\mathrm{BCDBCDBCDB}$，中时属于接到 $r$ 席的 AD 分量，色为 D。凡不碰 $u$ 的面环量都为零。环量和完整邻边表的关系见 [`Sole.remote`](Lean/ThirteenPulseCenter.lean#L72)、[`Sole.read_face`](Lean/ThirteenPulseRead.lean#L49)、[`Sole.local_two`](Lean/ThirteenPulseRead.lean#L75)。

给 $u$ 的邻点标两个字母。大写表示这批中读数固定，小写 $\mathrm a$ 表示中时固定 A 且在 $r$ 所在的 AD 分量。初始 A、D 均在另一侧。初始 C 只可能是 $z$。用以下七个点集，未归类的点仍保留在图中。

| 集合 | 出发、中时 | Lean 定义 |
|---|---|---|
| $M$ | $\mathrm{AC}$ | [`atAC`](Lean/ThirteenPulseContact.lean#L10) |
| $N$ | $\mathrm{DB}$ | [`atDB`](Lean/ThirteenPulseContact.lean#L11) |
| $U$ | $\mathrm{A}\mathrm a$ | [`atAA`](Lean/ThirteenPulseContact.lean#L12) |
| $V$ | $\mathrm{D}\mathrm a$ | [`atDA`](Lean/ThirteenPulseContact.lean#L13) |
| $Z_B$ | $\mathrm{CB}$ | [`atCB`](Lean/ThirteenPulseContact.lean#L14) |
| $Z_C$ | $\mathrm{CC}$ | [`atCC`](Lean/ThirteenPulseContact.lean#L15) |
| $Z_A$ | $\mathrm{C}\mathrm a$ | [`atCA`](Lean/ThirteenPulseContact.lean#L16) |

以 $[X,Y]$ 记邻边表上从 $X$ 到 $Y$ 的次数减反向次数。定义

$$
x=[M,N],\quad y=[M,V],\quad w=[U,N],\quad b=[M,Z_B],\quad c=[Z_C,N].
$$

在含 $u$ 的三角面上，原来的截线权沿两条轮辐都为零。第三边的正向标记恰好是后四种有向关系之一。反向时取负。由 [`contact_delta`](Lean/ThirteenPulseContact.lean#L32)、[`at_stop`](Lean/ThirteenPulseContact.lean#L37)、[`pulse_curl`](Lean/ThirteenPulseCurl.lean#L33) 逐面相加得到 [`Sole.four_rates`](Lean/ThirteenPulseRate.lean#L55)

$$
y+w+b+c=2. \tag{1}
$$

这里没有把总和 2 分给两张指定的面。重复和反向出现都一起计入。

## 三　若 $z$ 在两次观察中有一次能读到 A

这里的“能”指至少有一行实现。这个条件对应 [`hasA`](Lean/ThirteenPulseValues.lean#L57)。先看唯一例外 $Z_A$。

若 $z\in Z_A$ 且接到 $M$，相邻的 $M$ 点在时刻 1、6 都占 A。若接到 $N$，相邻的 $N$ 点在时刻 3、8 都占 A。$z$ 的两段分别从 C 到 A、从 A 到 D，不能在同一时刻也读 A。两种邻接都迫使 $z$ 在时刻 1 读 D、时刻 7 读 B。见 [`either_tick`](Lean/ThirteenPulseTicks.lean#L31)、[`ca_ticks`](Lean/ThirteenPulseTicks.lean#L44) 和 [`Sole.ca_pair`](Lean/ThirteenPulseBalance.lean#L51)。因此本节条件排除了这一例外。

在邻边表的非零部分，$M$ 的对面只能是 $N,V,Z_B$ 中的一类。$N$ 的对面只能是 $M,U,Z_C$ 中的一类。三者各自互斥且穷尽。用完整邻边表从任意集合流出的净量为零，分别在 $M,N$ 上求和，得到

$$
x+y+b=0,\qquad x+w+c=0.
$$

联立式 (1)，有

$$
\boxed{x=-1,\qquad y+b=1,\qquad w+c=1.} \tag{2}
$$

见 [`gates_at`](Lean/ThirteenPulseGates.lean#L31)、[`partition_zero`](Lean/ThirteenPulseSum.lean#L22)、[`Sole.balance`](Lean/ThirteenPulseBalance.lean#L73)。若 $z$ 在第一帧能读 D，则不可能固定在 $Z_C$，因此 $c=0,w=1$。若在第七帧能读 B，则 $b=0,y=1$。见 [`Sole.no_cc`](Lean/ThirteenPulseMissing.lean#L61) 和 [`Sole.no_cb`](Lean/ThirteenPulseMissing.lean#L72)。

### 从点集的净和回到物理点

从 $x=-1$ 取一对净次数为负的 $M,N$ 点。$M$ 每行第一帧都是 A，$N$ 每行第七帧都是 A。同样，从 $w=1$ 可取一对净次数为正的 $U,N$ 点，邻接 $N$ 的这个 $U$ 每行第一帧都是 D。从 $y=1$ 可取一对净次数为正的 $M,V$ 点，邻接 $M$ 的这个 $V$ 每行第七帧都是 B。见 [`Sole.main_edge`](Lean/ThirteenPulseChoice.lean#L51)、[`Sole.first_edge`](Lean/ThirteenPulseChoice.lean#L60)、[`Sole.last_edge`](Lean/ThirteenPulseChoice.lean#L70)。

为什么 **$H$ 随意给出的一对见证也要服从选中这条边的符号**？关键在“每行”。例如给出任意一个正号的第一帧见证 $a'$，把固定选出的 $M$ 点放进 $a'$ 的见证行。它们都与 $z$ 同读，而[同一行最多有一个](strip-order.md)这样的固定初色 A 邻点，所以两个物理点相等。再对第七帧独立使用这一论证，第二个端点也相等。见 [`Sole.match_first`](Lean/ThirteenPulseUnique.lean#L63)、[`Sole.match_last`](Lean/ThirteenPulseUnique.lean#L68) 和 [`Sole.record`](Lean/ThirteenPulseUnique.lean#L89)。

## 四　若 $z$ 在两次观察中都不能读 A

这时每行第一帧都是 D，第七帧都是 B。由 $b=c=0$ 和式 (1) 得 $w+y=2$。至少一项为正。

- **若 $w>0$**，取 $U$ 中与 $N$ 有非零净边的全部点，记为 $U'$。从 $U'$ 流向 $N$ 的净量仍是 $w$。流向 $N$ 以外的净量为 $-w$，所以必有 $a\in U'$ 和 $d\notin N$，满足 $\Phi_u(a,d)<0$。$a$ 邻接 $N$ 使它第一帧固定为 D，故 $d$ 不会是同读 D 的 $z$。$d$ 初色为 D，中时与根 A 相邻，排除 $N$ 后至少有一行中时为 C。在那一行，$a$ 在时刻 6 已占 A，迫使 $d$ 在时刻 7 读 B。
- **若 $y>0$**，取 $V$ 中与 $M$ 有非零净边的全部点。类似地可选 $a\notin M,d\in V$，满足 $\Phi_u(a,d)<0$。$d$ 邻接 $M$ 使它第七帧固定为 B，故 $a\ne z$。$a$ 初色为 A，中时有一行能取 B。这一行时刻 4 为 D，时刻 3 的 A 已由 $d$ 占用，迫使 $a$ 在时刻 1 读 D。

两条路都给出 $H_u(-,-,n)$ 且 $n<0$。这里需要的是同一张表中**同一批顶点**的进出平衡。只看某一张正贡献面，无法指定它另一侧的余边。见 [`keep_near`](Lean/ThirteenPulseCut.lean#L15)、[`opposite_sign`](Lean/ThirteenPulseCut.lean#L35)、[`Sole.dc_hit`](Lean/ThirteenPulseOther.lean#L51)、[`Sole.ab_hit`](Lean/ThirteenPulseOther.lean#L70) 和 [`Sole.no_a_negative`](Lean/ThirteenPulseMinus.lean#L51)。

## 五　两侧放回同一张图

先排除第四节情形。若有负的双负号净次数，转到另一端就给出正的双正号净次数。双正号保证该侧确实能读到 A，第三节已证明其净次数只能为负。故两侧都满足第三节的前提，见 [`Coherent.read_a`](Lean/ThirteenPulseZero.lean#L51)。

于是对于任意实际见证，有下表。

| 本侧同读 | 本侧净次数 | 另一侧同读 | 另一侧要求 | 结论 |
|---|---|---|---|---|
| $+,+$ | 负 | $-,-$ | 零 | 矛盾 |
| $-,+$ | 正 | $+,-$ | 正 | 不可能反号 |
| $+,-$ | 正 | $-,+$ | 正 | 不可能反号 |
| $-,-$ | 零 | 无须传递 | 无 | 无非零贡献 |

最后一行为什么是零？两次都能取得负号时，式 (2) 保证 $w=y=1$。用两次唯一性，第一端必是选出的 $U$ 点，第二端必是选出的 $V$ 点。这两点在同一个小块的中时都是 A，不能相邻。面表上若有非零净次数，它们就一定相邻。见 [`Coherent.mm`](Lean/ThirteenPulseZero.lean#L58)。其他三行分别见 [`Coherent.pp`](Lean/ThirteenPulseSigns.lean#L73)、[`Coherent.mp`](Lean/ThirteenPulseSigns.lean#L78)、[`Coherent.pm`](Lean/ThirteenPulseSigns.lean#L83)。

这说明任何实际见证的净次数都是零。可是只要第一帧和第七帧都能读 A，第三节的 $M,N$ 直接提供一条负的双正号见证边。若仅其中一次能读 A，另一次必有负号，第三节又给出正的混合见证边。两次都无 A 时，第四节仍有一条负的双负号见证边。这就给出了矛盾。

## 六　得到什么，还剩什么

- [`no_pair`](Lean/ThirteenPulseExclude.lean#L79) 排除控制分量恰为一条边。[`half_arms`](Lean/ThirteenPulseArms.lean#L78) 在给定两批回返且大块恰占一半时，使分量上每个点都在一条两步简单路上。这个结论不要求该点是中点。
- [`three_extended`](Lean/ThirteenPulseResult.lean#L71) 把结论接回三块反设。两个方向各有一个点，分别在自己的那一批十步中固定读到 $\mathrm{BCDBCDBCDB}$。至少有一个第三点与两点之一相邻，见 [`find_third`](Lean/ThirteenPulsePath.lean#L80) 和 [`arms`](Lean/ThirteenPulseArms.lean#L63)。
- [`small_BC_double`](Lean/ThirteenPulseResult.lean#L90) 给出充分条件。若恰有三张分组图，并且每张图上所有满足外侧条件且逐行翻向的自由 BC 分量都至多有两个点，则有五邻点双重复用。这里没有假定所有自由分量都至多有两个点。

本篇没有证明每个控制分量都能缩成一条边。若多一个 C 端，第一帧同读要与哪一个 C 点比较，已经需要重新论证。若有多个 B 端，总环量 2 还可能分散到多个中心。将分量收缩为一点会抹去这些记录，不能直接套用本篇的传递式。一般三块分支、更多分组及一般四色证明仍开放。

### 对原问题的回看

[十二项对边表](twelve-defect.md)、[接触面表](star-flux.md)和本篇的邻边表有不同的计数对象。最初的问题已在前面的整数预算中得到解答。单就四处旧校正项看，绝对值可以全部取 1，符号却被迫两正两负，见[精确计数](exact-slots.md)。本篇也先保留指向物理顶点的对应关系，再压成整数。若过早只取绝对值，式 (2) 与跨侧反号都无法使用。

本篇没有调用平面图构形分类表。两段时间读数由逐步转移和相邻异色推出。两次能否读到 A 分别作为命题处理，核对两个符号的四种逻辑组合。与本目录其他工作一样，Lean 执行形式检查和局部逻辑推理。在 `four-color/Lean` 下运行 `python -B verify.py --replay` 可复核。
