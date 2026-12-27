# 十二项里，剩下的四个位置能同时取等吗？

**星汉计划 · 观测与四色 · 第十三次推演 · 对边表专篇**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[本轮主文](two-halvings.md) · [上一轮的交点问题](paired-winding.md) · [离线交互页](two-halvings.html) · [研究首页](README.md)

> [后续局部证明](local-pair.md)已经能逐项回答标题中的带符号问题。只看两份受阻且都翻向的记录，当 $L=12,R=4$ 时，两行净量均为零。任选一个符号，至少两处的原始合读数与修正读数同时不向该方向贡献。见 [`two_of_four`](Lean/ThirteenTwoOfFour.lean#L90) 和 [`loss_reading`](Lean/ThirteenTwoOfFour.lean#L73)。[再作精确计数](exact-slots.md)得到旧校正项绝对值逐项等于 1，符号恰为两正两负。见 [`exact_four`](Lean/ThirteenOldCount.lean#L89)。[原始零项的计数](raw-winding.md)还说明，若只要求四个余位承担非零内项，不限总长，就恰有两处原始零项。放回十二项时非零内项已被排除。下文保留最初的推导及绝对值问题的条件。

**能排除十二项双向承担奇数倍双绕数，实际排除的是双向非零。** 这里有两种不同层次的回答，必须分开。

1. 在上一轮的两块设定、有向三角面和邻点沿面连通之下，如果每个起点都受阻，双向非零至少要有 **16** 个对边出现位置。十二项时，旧论证分给内项的八个位置已经太少，另外四处没有机会一起补上缺口。见 [`pair_sixteen`](Lean/ThirteenSixteen.lean#L414)、[`twelve_excluded`](Lean/ThirteenResult.lean#L153)。
2. 如果要指出一个**实际出现位置**，还有一条局部严格界。另加闭走法由三角形生成的条件，对有非零内项的候选分量，可选出一条表内有向边，对它的每个适用第三点，修正后的局部绝对值都严格小于 2。见 [`specific_defect`](Lean/ThirteenResult.lean#L110)。这里没有证明未修正的原始单项一定等于零。

第二条给出位置，第一条对十二项已经够用。下面从上一轮留下的两个 AC 根区开始，把这一区别说清楚。

## 一　先解决交点复用的计数单位

删去五邻点中心 $v$。固定五圈 $p,q,r,s,t$ 的颜色 $A,B,A,C,D$，同一边界上所有合法着色按 AD／BC 分组图分成至多两块。具体前提见 [Setup](Lean/ReturnMap.lean#L26)。取其中一块。起点 $\sigma$ 给每个自由分量选定初值。两轮五步检验都受阻记为 $\mathrm{live}(\sigma)$。把非 BC 的初始自由位固定。选两份起点 $\sigma,\tau$，它们在目标 BC 分量 $i$ 上取相反初值。允许它们在别的 BC 位上也不同。

[上一轮的交点定理](Lean/TwelveExtra.lean#L42)给出两个跨实现的相遇。两个根区在一份实现中彼此分开，另一份实现的半程 BD 路要分别遇到它们。仅由相遇不能断言两处都是对边表上的位置，也不能沿合并后的路段每经过一次就另记一次。

本轮的计数单位固定为[三角面上的对边出现](Lean/CoherentSquare.lean#L27)。一张面恰有一个顶点 $y$ 在 $i$ 中时，记下另两个顶点形成的有向对边 $(a,b)$。两端都是 AD。对面表逐项作这件事得到列表 $E_i$，其长为 $L$。同一顶点可以多次出现，同一条物理边也可以按不同面重复出现。**沿路径走了几次不会改变 $L$。**

把时刻 $k$ 读到 D 的指示量记为 $D_k(u)$。每份实现、每个物理顶点只有一条十时刻记录。相邻面共享的顶点在这份实现里必须用同一条记录。两份实现之间不要求记录逐时相同。

令 $N_\sigma$ 为这张表的整数净量，按项目约定，绕数为 $N_\sigma/5$，奇数倍双绕数对应 $N_\sigma=20k+10$。若第十步本位不翻向，净量自动为零。因此检验双向非零时，可假定两份记录在第十步都翻向。[整数分解](Lean/TenBalance.lean#L55)和[内项刚性](Lean/TwelveIntegral.lean#L117)给出

$$
N_\sigma=10(O_\sigma+I),\qquad N_\tau=10(O_\tau+I).
$$

$O$ 是外侧入口事件的带符号和，$I$ 是同一个整数，含符号。这里与 Lean 的 `innerSum … true` 对应。

若 $D_0(u)=D_7(u)$，称该记录在 $u$ 同侧。若两份记录都同侧，称为共同同侧。对边的两端在这个判据上相同。按有向起点计，共同同侧的出现数记为 $J$，其余记为 $R=L-J$。上一轮非零内项要求 $J\ge8|I|$、$R\ge4|I|$。十二项的纯内项临界情形正是 $|I|=1,J=8,R=4$。

## 二　旧界中的八处为什么要扩张成十二处

从一条与 $i$ 相邻的跨边 $(u,y)$ 读起，$u$ 在外，$y$ 在内。定义

$$
\begin{aligned}
M(u)&=[D_3(u)\lor D_4(u)],\\
H(u)&=[\neg M(u)\ \land\ (D_2(u)\ne D_5(u))],\\
B_\sigma(y)&=[(c^\sigma_0(y)=B)\ \longleftrightarrow\ M_\sigma(y)].
\end{aligned}
$$

这里的方括号取值为 0 或 1，逻辑运算按真值解释。$M$ 读出半程是否属于 BC。$H$ 等价于半程为 AD 且时刻 4 未被根分量命中。两块设定保证全受阻时半程的分组相同，$H$ 也相同。见 [`hinge_iff`](Lean/ThirteenFan.lean#L102)、[`equal_H`](Lean/ThirteenFan.lean#L207)。

现在有两种传递，方向相反。

- **沿面传递。** 若 $H(u)=1$，面 $(u,y,z)$ 的 $y,z$ 同属 $i$，则 $B_\sigma(y)=B_\sigma(z)$。沿相邻面继续走，这一位在同一扇区内保持。见 [`hinge_fan`](Lean/ThirteenFan.lean#L111)。
- **跨起点传递。** 初值在 $i$ 上相反，两份起点的 $B$ 位就在同一内点上相反。见 [`reverse_fan`](Lean/ThirteenFan.lean#L192)。

看一条共同同侧的对边。先把它定向为初色 D 的 $d$ 指向初色 A 的 $b$。因为冻结了非 BC 位，两行的这个方向相同。若 $H(b)=1$，则 $B_\sigma(y)=0$ 的一行必有 $D_4^\sigma(d)=D_5^\sigma(b)$。若它为 1，就在 $\tau$ 行用相同的等式。见 [`read_det_bit`](Lean/ThirteenFan.lean#L180)。

记

$$
D=D_4^\sigma(d)+D_4^\tau(d).
$$

由 $B$ 位挑出的那个已知值记作 $c$。所以 $D-c$ 仍然只是一个 0 或 1。这个事实使我们能把每次出现的上界压到 1。

### 怎样改写单项而不改变总数

记旧的同侧有向权为 $K_\sigma=$ `sameDet`。它在表上的总和是 $2I$，另一份起点同样如此。对共同同侧的 $d\to b$，两行相加的这一项等于 $D\,H(b)$。见 [原始和式](Lean/ElevenLedger.lean)与 [`det_forward`](Lean/ThirteenFan.lean#L211)。

在共同同侧处取顶点势 $\phi(d)=1-D,\ \phi(b)=H(b)$。跨边修正 $T(b,y)$ 在 $H(b)=1$ 时取 $-1-2c$，否则取零，$T(d,y)=0$。非共同同侧处两种修正均取零。计算

$$
Q(d,b,y)=3(K_\sigma+K_\tau)(d,b)-(\phi(b)-\phi(d))+T(b,y)-T(d,y).
$$

在共同同侧处，直接代入得到

| 条件 | 修正后的单项 | 绝对值上界 |
|---|---|---|
| $H(b)=0$ | $1-D$ | 1 |
| $H(b)=1$ | $2(D-c)-1$ | 1 |

反向读边只改符号。非共同同侧的两行贡献相加后为零。见 [`det_off_both`](Lean/ThirteenFan.lean#L217)、[`fan_front`](Lean/ThirteenFan.lean#L309)、[`fan_unit`](Lean/ThirteenFan.lean#L350)。

势差在闭合的对边表上消去。跨边项需要更仔细。若一张面只有一个内点，跨边项给出上式中的差。若面有两个内点，[`hinge_fan`](Lean/ThirteenFan.lean#L111) 保证它们对同一外点给出相同修正。将这些面按真实有向边重数相加，跨边正反抵消。这里用的是 [`incidence_bound`](Lean/ThirteenFan.lean#L235)，不需要把某个顶点周围的所有接触都当成同一扇区。

最后剩下 $3(2I+2I)$，每个共同同侧位置至多承担一个单位，所以

$$
\boxed{12|I|\le J},\qquad 4|I|\le R,\qquad \boxed{16|I|\le L}.
$$

见 [`fan_total`](Lean/ThirteenFan.lean#L374)、[`inner_pair_sixteen`](Lean/ThirteenFan.lean#L411)。特别是 $L=12,R=4$ 时，$12|I|\le8$，由整数性 $I=0$。这是 [`four_remaining`](Lean/ThirteenResult.lean#L134) 的第一种用法。即使允许四个余位全额用尽，旧的八处也无法提供一圈所需的十二个单位。

## 三　能否真的在余位中指出一处严格损失

可以给出带位置的结论。这一步还要说明局部修正和空间前提。先定义一个入口标记

$$
P_\sigma(a)=[\neg D_0^\sigma(a)\land\neg D_1^\sigma(a)\land D_7^\sigma(a)].
$$

在对边上，它挑出初色 A、不同侧、起点被 $p$ 的 AC 根分量命中的位置。设 $\mu(a,y)$ 在没有标记时为 0。有标记时，若 $M_\sigma(a)$、$D_7^\tau(a)$ 和 $D_2^\sigma(y)=D_5^\sigma(y)$ 同时成立则为 $+1$，否则为 $-1$。沿内边换第三点时，这个跨边修正仍满足消去所需的不变性。见 [`mark_stay`](Lean/ThirteenToll.lean#L233)。

把两行的旧异侧通量 `oppPass` 相加，扣除旧的 `sharedPot` 之差，记为

$$
W_{ab|y}=W^\sigma_{ab|y}+W^\tau_{ab|y}-(\psi(a)-\psi(b)).
$$

此处的 $W$ 只用于对边表。主文使用另一种独立定义的全图边权。在 $I\ne0$ 的候选情形，[`mark_any`](Lean/ThirteenToll.lean#L326) 证明

$$
\left|2W_{ab|y}-(\mu(b,y)-\mu(a,y))\right|
\le 2[\text{非共同同侧}]-P_\sigma(a)-P_\sigma(b).
$$

于是有标记的入口会使所在边的修正绝对值至多为 1。把同一个端点在入边和出边上的损失相加，再按面消去跨边修正。记 $C_\sigma$ 为按有向起点计的入口数，得到 [`port_budget`](Lean/ThirteenToll.lean#L356)

$$
4|I|+C_\sigma\le R.
$$

### 为什么一定有入口，或者有一条非零周期

从非零内项提取十级交界圈，在连续的 $7,8,9$ 层上取 $y,z,w$，看 $yz$ 异侧三角面的第三点 $u$。这里用到上一轮的[第七层与第九层的分离](Lean/TwelveRegionSplit.lean)。$y,z$ 同在 $i$ 中，$y$ 通过 AC 路接到 $p$，$z$ 初色 B 且半程仍是 B。$u$ 属于 AD。

- 若 $M(u)=0$，十时刻的相邻窗口约束与面连通给出一个真实入口。见 [`low_port`](Lean/ThirteenStrict.lean#L259)。
- 若 $M(u)=1$，$u$ 在一个自由 AD 分量 $j$。它若从 A 出发，就因紧邻 $y$ 而接到 $p$，与 $z$ 的记录冲突。它只能从 D 出发。把 $j$ 单独翻向，$u$ 就成了 A。$z$ 的初色仍为 B。现在必须解释，原先从 $p$ 到 $y$ 的 AC 路为何不能靠改道避开问题。

为此在每条实际边上放一个整数。由 $i$ 进入 $j$ 记 $+1$，从 $j$ 回 $i$ 记 $-1$，其余为零。每个实际三角形上计数闭合，见 [`throat_closed`](Lean/ThirteenStrict.lean#L53)。若这个边权是某个顶点势的差，路径可以合并、拆开、折返，同一对端点间的总增量不变。[`protect_ac`](Lean/ThirteenStrict.lean#L132) 证明，若沿 $j$ 没有可用的带标记入口，那么单翻后仍可将 $p$ 接到 $y$。新 A 又触发了同一邻边冲突。见 [`cross_mask_clash`](Lean/ThirteenStrict.lean#L203)、[`high_port`](Lean/ThirteenStrict.lean#L300)。

因此，或者有入口，或者这张图上有一个不能写成势差的整数边权。后一种情况还能提取一条起点不重复的闭走法，其整数和为正。见 [`port_or_hole`](Lean/ThirteenStrict.lean#L331)、[`rest_or_period`](Lean/ThirteenStrict.lean#L395)。

为得到无条件的局部严格性，需要在本节前提中加入 `TriangleSpan`，即删点图上每条闭走法的整数边链都由实际三角形边界生成，允许补入和删去正反边对。这个条件比只给五圈一张有向面表要求更多。可用 [TriangleOrder 的组合证书](Lean/ThirteenFillRules.lean)推出它。于是非零周期不可能存在。

这就得到 [`specific_defect`](Lean/ThirteenResult.lean#L110) 所说的一个实际出现位置 $(a,b)\in E_i$，$a$ 为非共同同侧的入口，**对所有**与 $a,b$ 相邻且在 $i$ 中的第三点 $y$，上式左边都严格小于 2。再由 [`rest_even`](Lean/ThirteenStrict.lean#L369) 的偶性，

$$
\boxed{R\ge4|I|+2},\qquad \boxed{L\ge16|I|+2}\quad(I\ne0).
$$

见 [`rest_strict`](Lean/ThirteenStrict.lean#L428)、[`inner_pair_eighteen`](Lean/ThirteenStrict.lean#L440)。原先四个余位现在至少要六个。这个结论按有向出现位置陈述，没有计算“互不相同的路径有几条”。

## 四　内项为零时，为什么两个外项仍然要十六处

上面的整数估计还不能单独排除 $I=0,\ O_\sigma O_\tau\ne0$。外项需要另一种计数。

在对边 $d,b$ 上，若 $d$ 满足 $D_0,D_6,\neg D_3$ 而 $b$ 满足 $D_3$，就有一个[外项事件](Lean/SixCurrent.lean#L47)。被 $p$ 的起点根分量命中、但没有任何这种相邻事件的端点，称为备用入口。两份记录至少有一份把它当备用入口就计入 $C$。再以 $T$ 计初色为 A、没有计入备用入口、且至少一份记录同侧的出现数。全部按有向起点计。[`outer_account`](Lean/ThirteenReserve.lean#L259) 给出

$$
6|O_\sigma|+6|O_\tau|+2C+2T\le L.
$$

关键是 $C\ge2$。每份非零外项都迫使某条绕行路径有一个单翻前后仍接到 $p$ 的入口。若两份记录只带来一个备用出现，两个入口就要落在同一个外点。沿两条路径分别找到从该点送往内点的第一条跨边。从两侧三角面的真实第三点和十时刻记录可推出 $H=1$，而两条跨边需要相反的 $B_\sigma$ 位。见 [`first_relay`](Lean/ThirteenReserve.lean#L310)、[`feed_signal`](Lean/ThirteenSixteen.lean#L166)。

由第二节的扇内传递，它们不能位于同一个连续扇区。[`two_sectors`](Lean/ThirteenSixteen.lean#L286) 对两个扇区分别按面计数，即使它们使用同一个外点，也至少有两次有向出现。这样得出 [`spare_twice`](Lean/ThirteenSixteen.lean#L395)。两个外项都是非零整数时，

$$
L\ge 6+6+2\cdot2=16.
$$

结合第二节，[`pair_sixteen`](Lean/ThirteenSixteen.lean#L414) 成立。更强的量词见 [`short_direction`](Lean/ThirteenFinish.lean#L58)。固定所有非 BC 位后，若 $L<16$，有一个本位初值，使其他 BC 位任意选择时净量都为零。这个初值可以对每个短分量分别选，再同时写入同一份实现。

## 五　两条进一步的独立检验

### 两次等分可以排除反设中的全部内项

改用无双重复用的反设。此时五步把整块双射到另一块，起点和半程各自都有完整的自由位选择。仍看 $7,8,9$ 三层和异侧第三点 $u$。若有非零内项，就能得到 $z_0=B,\ y_5=D,\ z_5=B$，以及 $u$ 在一个自由 AD 分量中。令

$$
U=[(u_0=D)\leftrightarrow M(u)],\quad Z=[z_0=C],\quad
Y=[y_5=D],\quad T=[z_5=B].
$$

同一面上的时间窗口给出三个逐行约束，见 [`three_early`](Lean/ThirteenVanish.lean#L129)、[`banned_face`](Lean/ThirteenVanish.lean#L272)。

$$
Y\Rightarrow U,\qquad
\neg U\land\neg Z\Rightarrow\neg T,\qquad
Y\land Z\Rightarrow T.
$$

原起点有 $Y,T,\neg Z$。单翻 $u$ 的自由位使 $U$ 变假，又保持 $\neg Z$，故 $Y,T$ 也各有变假的见证。现在可以精确等分两次。

1. 在全部起点上，翻 $u$ 的初始位使 $U$ 等分，翻 $y$ 的半程自由位使 $Y$ 等分。有限集合上 $Y\subseteq U$，两者同样大，所以 $Y=U$。
2. 限制到 $Y$。初始时翻 $i$ 不动 $u$，于是保持 $U=Y$，并使 $Z$ 等分。半程时 $z$ 与 $y$ 属于不同组，翻 $z$ 的自由位保持 $Y$，并使 $T$ 等分。在这一片中 $Z\subseteq T$，故 $Z=T$。

这与原起点的 $Y,T,\neg Z$ 矛盾。[`two_halvings`](Lean/ThirteenVanish.lean#L212) 与 [`inner_forced_zero`](Lean/ThirteenVanish.lean#L326) 因而给出任意长度的内项归零。这里不用邻点沿面连通和 `TriangleSpan`。使用了无双重复用的反设，不能把它擅自弱化为只看两份受阻记录。

### 十六项与共同选向

加入 `TriangleSpan` 后，还可在“所有起点受阻”的条件下同时处理所有不足十八项的表。困难在于同一位的两份非零见证可能还在许多其他位上不同。只分析相邻的两行不能自动解决这个问题。

[`true_overlap`](Lean/ThirteenDoors.lean#L105) 找到一次真实的共同接触。[`tight_ports`](Lean/ThirteenEighteen.lean#L67) 把十六项双外项非零的极限情形限制到两个外部 A 入口。删去目标分量后，从 $s$ 仍可到达的区域只由底图决定。[`paste_ext`](Lean/ThirteenDoors.lean#L291) 沿这个区域拼接两份起点，保留每个自由分量的一整位。[`no_transfer`](Lean/ThirteenEighteen.lean#L116) 说明一次内部绕行若能把两个不同入口接通，就可用保存下来的两条外部前缀把两根相接，违反受阻。于是再多次绕行也不能改变相应外部接点的可达性。[`ext_constant`](Lean/ThirteenEighteen.lean#L157) 将这个不变量传给一批同时待选的位。

最后 [`solve_short`](Lean/ThirteenEighteen.lean#L223) 允许先指定表外所有位，再给指定集合里的短表共同选一份使各净量为零的实现。它没有声称每个十六项分量都有一个独立于所有其他位的固定方向。

## 六　两条路线在哪里汇合

[整数绕数的旧结论](Lean/ElevenGlobal.lean#L36)要求无双重复用时，每份起点上总有某个自由 BC 分量承担奇数倍双绕数。短表的共同选向因此分别给出 [`fourteen_double`](Lean/ThirteenFinish.lean#L115) 与 [`sixteen_double`](Lean/ThirteenEighteen.lean#L246)。

[主文的逐面证明](two-halvings.md)另取一个全图边权，直接排除两块整体受阻的可能性，不再限制对边长度。它用的是无双重复用的反设。上面的短表证明仍有单独价值，尤其是 [`twelve_excluded`](Lean/ThirteenResult.lean#L153) 直接给出了两份指定初值的净量结论，证明链没有使用主文的两块整体矛盾来消去这个问题。

这两个层次也给出了不同的复核入口。要检查原题，从 [ThirteenResult](Lean/ThirteenResult.lean) 回读 [ThirteenSixteen](Lean/ThirteenSixteen.lean) 和 [ThirteenFan](Lean/ThirteenFan.lean)。要检查哪一步真正需要填充，从 [ThirteenStrict](Lean/ThirteenStrict.lean) 的 `rest_or_period` 开始。
