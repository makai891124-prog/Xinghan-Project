# 四个余位里，有几处无法向同一个方向取等？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [主文](two-halvings.md) · [十二项专篇](twelve-defect.md) · [交点](contacts.md) · [三分之一](third.md) · [Lean 总入口](Lean/Study.lean)

> [后续的精确计数](exact-slots.md)把下文的至少两处改进为恰有两处修正读数严格反向，另两处严格正向。原始合读数在反向的两处可以为零。[`no_flat_times`](Lean/ThirteenNeverFlat.lean#L39) 已排除第三节曾专门补偿的特殊配对。下文保留第一种计数证明。

> 两条路相遇以后走同一段，能否把这段路在两个交点处分别使用，恰好把剩下的四个空位全填满？

**指定正向或反向以后，至少两处连正贡献都给不出来。** 这对原始合读数和修正读数同时成立。可以只取两份实现，允许它们在别的 BC 分量上也有差异。证明不必假定所有实现都受阻。用到的空间条件也可以分层。

| 想得到什么 | 在下面的两行条件上还需要什么 | Lean |
|---|---|---|
| $L<16$ 且 $R<6$ 时，两行内项、外项、净量全为零 | 无 | [`four_both_zero`](Lean/ThirteenOuterRest.lean#L87) |
| $L<16$ 且 $R=4$ 时，每一方向至少两处同时失效 | 无 | [`two_of_four`](Lean/ThirteenTwoOfFour.lean#L90)、[`loss_reading`](Lean/ThirteenTwoOfFour.lean#L73) |
| $L=12$，不指定 $R$，双向非零不可能 | 邻点沿面连通，第一行只翻本位的起点也受阻 | [`local_same`](Lean/ThirteenLocalPair.lean#L56) |
| 两行都非零则 $L\ge16$ | 邻点沿面连通，两行各自只翻本位的起点也受阻 | [`local_sixteen`](Lean/ThirteenLocalResult.lean#L39) |
| 非零内项迫使一处严格绝对值损失或一个相邻出口 | 邻点沿面连通，闭走法可由三角形生成 | [`site_or_exit`](Lean/ThirteenLocalSite.lean#L37) |

## 一　两份记录，三个顶点，一个出现位置

沿用 [Setup](Lean/ReturnMap.lean#L26) 的有限支撑平面五圈和**至多两张 AD／BC 分组图**。删去中心，五个边界顶点 $p,q,r,s,t$ 读为 $A,B,A,C,D$。取同一分组图里的起点 $\sigma,\tau$，冻结所有非 BC 自由位，在 BC 分量 $i$ 上取相反初值。两份都经过两轮受阻的五步。先考察第十步后两份都翻转 $i$ 的情形。若有一份没有翻，其净量直接为零，双向非零已排除。

基础空间条件是同一张有向三角面表，内边的相反方向相消，余边是给定五圈。把恰有一个顶点 $y$ 属于 $i$ 的面循环写成 $(y,a,b)$，保留三元组。投影掉 $y$ 恰好逐项恢复原对边表，连次序和重数也保留。见 [`tips`](Lean/ThirteenTips.lean#L36)、[`forget_tip`](Lean/ThirteenTips.lean#L40)。其长记为 $L$。

在一行中，若外端点在时刻 0 和 7 的 D 指示量相等，称为同侧。这一判据在一条对边的两端相同。两行都同侧的出现计入 $J$，其余计入 $R=L-J$。四个余位就是 $R=4$。它们未必对应四条互不相同的物理边。

[两个 AC 根区与另一行 BD 路的相遇](Lean/TwelveExtra.lean#L42)保证了接触。接触可能远离对边表。这里把路径重合产生的约束传到面上，每份实现都用同一个函数 $u\mapsto(c_0(u),\ldots,c_9(u))$，不会为第二次经过的顶点再选一条记录。两行之间只使用已证明的相容性，不把两个函数认作相等。

## 二　为什么十二项放不下一圈内项

[整数分解](Lean/TenBalance.lean#L55)与[内项刚性](Lean/TwelveIntegral.lean#L117)给出

$$
N_\sigma=10(I+O_\sigma),\qquad N_\tau=10(I+O_\tau).
$$

$N/5$ 是绕数。$N=20k+10$ 对应奇数倍双绕数。最容易忽略的是两行共用带符号整数 $I$，外项 $O$ 则分别读取。

把两行的同侧权之和记为 $K$，原始异侧权之和记为 $W$。在这张三元组表上，$\sum K=4I$，$\sum W=-4I$。取顶点势 $\Phi$ 和跨边修正 $T$，把每项合成

$$
Q(y,a,b)=12K(a,b)-3W(y,a,b)-(\Phi(b)-\Phi(a))+4(T(b,y)-T(a,y)).
$$

$\Phi$ 按两行同侧、只有一行同侧、都不同侧三种条件选择。[定义在这里](Lean/ThirteenJunction.lean#L27)。若外点在半程属于 AD，且在时刻 4 未被根命中，内点的一个布尔读数沿相邻三角面保持，而在两行间反转。这个信息限制了共同同侧的贡献。只有一行同侧时，另一行的异侧读数同时受同一个第三点约束。可对照 [扇区传递](Lean/ThirteenFan.lean#L111)、[`single_read`](Lean/ThirteenMixedPass.lean#L92) 和 [`contribution_unit`](Lean/ThirteenJunction.lean#L84)。

当 $I\ne0$，共同同侧处 $|Q|\le4$，其余处 $|Q|\le3$。对面求和，顶点差消去。跨边修正也消去，含两个内点的面上用到刚才的相邻传递。因而

$$
60|I|=|12\cdot4I-3(-4I)|\le4J+3R=4L-R.
$$

再用已有的 $4|I|\le R$，得到 $16|I|\le L$，这个结论也覆盖 $I=0$。见 [`local_budget`](Lean/ThirteenLocalFan.lean#L28)、[`inner_two_rows`](Lean/ThirteenLocalFan.lean#L90)。这里没有使用全体起点受阻。另一边，对单行使用六级整数势，得到 [`outer_in_rest`](Lean/ThirteenOuterRest.lean#L45)

$$
6|O_\sigma|\le R,\qquad 6|O_\tau|\le R.
$$

于是 $L=12,R=4$ 强迫 $I=O_\sigma=O_\tau=0$。这已经排除了目标情形。下面再追问，能否在四个真实出现位置上读到这种失败。

## 三　把失败落实到四个位置

令 $\phi$ 为原有的共同势，$\mu$ 为[入口标记修正](twelve-defect.md)。本节的 $W$ 尚未扣除任何势差。[`slotRead`](Lean/ThirteenSlotRead.lean#L32) 对同一项给出两次读数

$$
U=2W,\qquad V=2[W-(\phi(a)-\phi(b))]-(\mu(b,y)-\mu(a,y)).
$$

两者在共同同侧处均为零，总和都等于 $-8I$。更关键的是，对任意 $\varepsilon\in\{1,-1\}$，

$$
\varepsilon U>0\quad\Longrightarrow\quad\varepsilon V>0.
$$

见 [`slot_total`](Lean/ThirteenSlotRead.lean#L48) 和 [`same_sign`](Lean/ThirteenSlotSign.lean#L69)。所以找出 $\varepsilon V\le0$ 的真实余位，就同时找到了 $\varepsilon U\le0$ 的余位。这里的 $U$ 是两行原始项合读后乘二，不表示任意一行的单项。

**为什么非正的至少有两处？** 仅凭总和为零，仍可能出现三个同号和一个异号。要排除这种分配，先要处理一个会使局部绝对值过大的特殊情形。

- 在初色 D 指向初色 A 的方向，通常 $|V|\le2$。见 [`slot_regular`](Lean/ThirteenRegularSlot.lean#L33)。
- 若一行的内点初色为 B，时刻 2 到 5 都不读 D，另一行在时刻 2、5 都读 D，这一配对模式会沿内边传遍分量。若两行在这条对边都不同侧，就有 $U=8,V=6$，反向同时取负。见 [模式的传播](Lean/TwelveFlat.lean)、[`flat_double`](Lean/ThirteenFlatSlot.lean#L55)、[`slot_swap`](Lean/ThirteenSlotSign.lean#L25)。
- 在分量出现该模式时，对两行都不同侧的初色 A 端点赋势 $\psi=4$，其余取零。这样 $V-\Delta\psi$ 把 $6$ 降到 $2$，反向把 $-6$ 提到 $-2$，符号保持。整表所减为零。见 [`flatPot`](Lean/ThirteenRegularSlot.lean#L28)。

记 $m_\varepsilon$ 为余位中 $\varepsilon V\le0$ 的出现数，$\Delta\psi=\psi(b)-\psi(a)$。把每一项写成 [`loss_edge`](Lean/ThirteenLossEdge.lean#L66) 的不等式

$$
[\text{余位}]\le \varepsilon(V-\Delta\psi)+3[\text{余位且 }\varepsilon V\le0].
$$

在有利的余位，正整数至少为 1。其余余位最低为 $-2$，补 3 足够。求和便得 [`signed_loss_budget`](Lean/ThirteenTwoOfFour.lean#L31)

$$
\boxed{3m_\varepsilon\ \ge\ R+8\varepsilon I}.
$$

代入 $R=4,I=0$，**每个方向都有 $m_\varepsilon\ge2$**。两个方向可以挑到不同位置。进一步，[`four_alternative`](Lean/ThirteenFourSigns.lean#L101) 给出二择一。要么存在一处 $U=V=0$，要么 $V$ 恰有两正两负。后来 [`exact_four`](Lean/ThirteenOldCount.lean#L89) 排除了前一分支，证明了后一种符号分配。因而不能据此宣称某个原始项必为零，也不能无条件宣称某处 $|V|<2$。

## 四　严格绝对值损失与两份实际出口

若有初色 A、不同侧且沿 AC 连到 $p$ 的表端点，则取到的有向位置对**所有**合法第三点都有 $|V|<2$。见 [`port_unit`](Lean/ThirteenFourSigns.lean#L27)、[`port_losses`](Lean/ThirteenFourSigns.lean#L44)。这时即便第三点来自复用的路径，也不会改变严格性。

另加邻点沿面连通和闭走法的三角形填充。若 $I\ne0$，在十级交界圈取相邻的 7、8 层，读不同侧那一面的第三点。若它所在的 AD 分量被固定，可对跨分量的有向边权积分，把路径约束传到一个真实入口。若它所在分量可翻，尝试只翻这一位。新行若仍能在前五次检查中全部受阻，原有 AC 根连接和第三点记录会发生冲突。见 [`gateCross_closed`](Lean/ThirteenPinnedGate.lean#L35)、[`pinned_contact`](Lean/ThirteenPinnedGate.lean#L110)、[`five_clash`](Lean/ThirteenGateFive.lean#L59)。

由此 [`site_or_exit`](Lean/ThirteenLocalSite.lean#L37) 给出以下两种可能，至少其一成立。

1. 有表内严格损失位置，且 $R\ge4|I|+2$、$L\ge16|I|+2$。
2. 有一个与 7、8 层相邻的自由 AD 分量。只翻它就能在前五次检查中找到出口。

若 $R\le4|I|$ 或 $L\le16|I|$，两行分别给出第二种出口。翻动的 AD 位可以相同，所得两份起点仍不同，因为原先相反的 BC 位没有改动。见 [`two_close_exits`](Lean/ThirteenLocalSite.lean#L96)。

## 五　不预设余位数时，下一道门槛在哪里

只取两行已经有 [`unmarked_cost`](Lean/ThirteenSharedCost.lean#L114)。早先要求第一行单翻也受阻的版本是 [`shared_cost`](Lean/ThirteenSharedCost.lean#L172)

$$
12|I|+6|O_\sigma|+6|O_\tau|\le L.
$$

沿 AC 路取第一次真正换入口的地方。同一入口的反复到访可以略去。若两行复用相同两道入口，沿面传递限制了两处到达所能共用的扇区。见 [`first_change`](Lean/ThirteenFirstChange.lean#L120)、[`reuse_ports`](Lean/ThirteenReusePorts.lean#L56)、[`outer_signal`](Lean/ThirteenOuterSignal.lean#L61)。对两份单翻起点都受阻的情形，双向非零至少需要十六项。若原先两行本来就只差 $i$，这两个单翻起点就是它们自己，见 [`local_fourteen`](Lean/ThirteenLocalResult.lean#L56)。

有三角形填充且 $L<18$ 时，[`sixteen_dichotomy`](Lean/ThirteenSixteenExits.lean#L85) 把双向非零压到 $L=16$，两份净量绝对值均为 10。

- **纯内项。** 两行净量相同，各自翻一处相邻 AD 位就有出口。
- **纯外项。** 外侧两道入口交换根区。按整块自由分量取一行的外部和另一行的内部，再反过来取一次，得到两份不同的五步出口。拼接后仍在同一张图上，保持共同初值。见 [`swapped_ports`](Lean/ThirteenSwapDoors.lean#L44)、[`mix_early`](Lean/ThirteenMixEarly.lean#L77)。两行还必须在本位之外各有一个外部和内部的 BC 差异位，二者不同。见 [`splitChanges`](Lean/ThirteenSplitChanges.lean#L45)。

删去目标分量后从 $s$ 仍可到达的顶点数给出严格次序。纯外项所需的内部差异位在这个次序上更大。因此能按有限次序同时选位。若所有 BC 分量都短于十八项，任意冻结值下，要么冻结范围内有出口，要么只改一个 AD 位就有前五次检查内的出口。见 [`outside_increases`](Lean/ThirteenOutsideSize.lean#L59)、[`choose_local`](Lean/ThirteenRankChoice.lean#L85)、[`nearby_exit`](Lean/ThirteenRankChoice.lean#L109)。

更一般地，若上述出口都没有，[`odd_remainder`](Lean/ThirteenLocalEnd.lean#L52) 提取一对至少十八项的双向奇绕见证，所有发生差异的 BC 位的外部可达数均不更大。对满足该定理所用受阻与无相邻出口条件的见证，若 $L<24$，[`odd_below_twentyfour`](Lean/ThirteenLocalEnd.lean#L77) 只留下纯内项或纯外项，净量绝对值均为 10。纯内项还要求两行都有严格损失位置且 $R\ge6$。

这给出按位置追踪的局部信息。[全局两块证明](two-halvings.md)另有一条不限制长度的路线。[三分之一估计](third.md)计数的是所有起点中的五步出口。三者的问题和量词不同。以上结果没有消去任意多张分组图的一般困难，也没有从任意平面图完成到本项目五圈条件的全套归约。
