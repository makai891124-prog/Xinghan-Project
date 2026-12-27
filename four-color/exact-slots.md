# 四个余位的确切符号，和两条路共用一个入口的代价

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [主文](two-halvings.md) · [十二项](twelve-defect.md) · [局部推导](local-pair.md) · [交点](contacts.md) · [离线交互页](two-halvings.html) · [Lean 总入口](Lean/Study.lean)

> 两条路合并以后，共用的事实究竟在什么地方限制了四个位置？

**四个旧校正项，每一项的绝对值都等于 1，两正两负。** 指定一个方向以后，有两处给出的恰是反方向单位。若要求至少有一项的绝对值小于 1，则在同样的局部假设下，逐项等式给出了相反的条件结论。这里没有断言实际存在满足这些假设的图。

更一般地，入口可以用同一张表上的两行记录共同标出。删去接触这些入口的所有项，正负单位减少得一样多，内部整数环绕丝毫不变。

## 一　三种读数要分开

沿用 [两行条件](local-pair.md) 和 [Setup](Lean/ReturnMap.lean#L26)。五圈固定，全部同边界实现至多有两张 AD／BC 分组图。取同一块中的两行 $\sigma,\tau$，冻结非 BC 自由位，目标 BC 分量 $i$ 的初值相反，其他 BC 位可以不同。两行均走过两轮受阻的五步，且第十步在 $i$ 上都翻向。若一行不翻向，它在该位的净量已经为零。计数只要求同一张有向三角面表，内部边反向抵消，余下指定五圈。

把恰有一个内顶点 $y\in i$ 的三角面循环写为 $(y,a,b)$。每次出现都保留。全部 $L$ 项中，两行的 $D_0$ 与 $D_7$ 都相等的记为共同同侧，其余 $R$ 项称为余位。这里 $D_k(u)$ 表示该行时刻 $k$ 的颜色为 D。对边两端的同侧判据相同。记 $M(u)=[D_3(u)\lor D_4(u)]$。两行在 $M$ 上相同。

令 $W$ 是两行异侧读数之和，$\phi$ 是原有共同势，$\mu_\sigma$ 是第一行入口标记。沿用[上一份笔记](local-pair.md)的 $U,V$，中间加回上一轮的校正量 $w$。

| 逐项表达式 | 含义 | 整表之和 |
|---|---|---|
| $U=2W$ | 未扣势差的合读数加倍 | $-8I$ |
| $w=W-\phi(a)+\phi(b)$ | [上一轮的校正项](Lean/TwelveJointSize.lean)，本篇 [`oldSlot`](Lean/ThirteenOldUnit.lean#L30) | $-4I$ |
| $V=2w-\mu_\sigma(b,y)+\mu_\sigma(a,y)$ | 再计入第一行入口 | $-8I$ |

这里 $I$ 为两行共用的带符号内项。三者在共同同侧处均为零。下文的逐项结论只涉及余位。见 [`old_common`](Lean/ThirteenSlotExact.lean#L30)、[`old_sum`](Lean/ThirteenOldCount.lean#L27)、[`half_slot`](Lean/ThirteenSlotExact.lean#L36)。

## 二　十时刻记录排除了一种看似合法的配对

上次给 $V$ 作上界时，曾给一类特殊窗口单列补偿势。一行在 2 至 5 时刻都没有 D，另一行在时刻 2、5 都有 D。仅按两份窗口分别推算时，它会给出过大的读数。

重新问第一行的时刻 5 还能否自由选。在支撑中的任意顶点，若

$$
\neg D_3\ \land\ \neg D_4\ \land\ (D_2\leftrightarrow D_5),
$$

该点在时刻 4 已被根命中。在半程它所属的根分量把时刻 5 的**颜色**固定下来。另一行的同一物理顶点只要也经过两轮受阻，就得在时刻 5 读到同色。于是上述配对会要求同一颜色既是 D 又非 D。见 [`pulse_five`](Lean/ThirteenNeverFlat.lean#L30)、[`no_flat_times`](Lean/ThirteenNeverFlat.lean#L39)、[`never_flat`](Lean/ThirteenNeverFlat.lean#L46)。这一步连本位是否翻向都没有用。

这正是保留顶点身份的效用。分开写下两段各自可读的时间序列，仍可能丢掉它们共用的根分量约束。

## 三　逐项单位与精确符号数

暂按初色 D 端 $d$ 指向初色 A 端 $b$ 读，反向时整体变号。两行的初色在这两端相同。

**若 $M(d)=1$**，每行异侧读数只能是 0 或 2。由上节排除的配对和[通常窗口界](Lean/ThirteenRegularSlot.lean)，不能同时取 2。于是 $W\in\{0,2\}$，而 $\phi(d)-\phi(b)=1$，故 $w=\pm1$。

**若 $M(d)=0$**，同一行不同侧时，沿三角面三个顶点的时间窗口可精确读出

$$
W_\sigma=[M(y)\leftrightarrow D^\sigma_8(y)]-[D^\sigma_5(d)].
$$

见 [`pole_pass`](Lean/ThirteenLowExact.lean#L49)。两行都不同侧时，$y$ 的初色互反，故第 8 时刻的 D 指示量也互反，第一项相加恰为 1。外端点 $d$ 初色为 D，所以时刻 2 不读 D。由两行共有的 $H=[\neg M\land(D_2\ne D_5)]$，$D_5(d)$ 在两行相同。若只有一行不同侧，同侧行给零且 $D_5(d)$ 为假，另一行的读数为 1。因而两种情况下都有

$$
w=W=1-2[D^\sigma_5(d)].
$$

见 [`paired_eight`](Lean/ThirteenNeverFlat.lean#L56)、[`low_five_same`](Lean/ThirteenNeverFlat.lean#L70)、[`low_sum`](Lean/ThirteenOldUnit.lean#L41) 和 [`old_unit`](Lean/ThirteenOldUnit.lean#L99)。以上结论对这条对边的**每个适用第三点**成立。

当初色 A 端 $b$ 在第一行不同侧且被 $p$ 的 AC 根命中，称其为第一行入口。记号为 $P_\sigma(b)$。入口标记的绝对值至多为一，旧的入口估计又给出 $|2w-\mu_\sigma(b,y)|\le1$，因此标记必须等于 $w$。由 [`mark_of_port`](Lean/ThirteenSlotExact.lean#L43)、[`slot_exact`](Lean/ThirteenSlotExact.lean#L62) 得

$$
V=\begin{cases}
w &\text{一端是第一行入口},\\
2w &\text{否则}.
\end{cases}
$$

这决定了绝对值严格变小的充要条件。$V$ 在余位从不为零。

记 $m_\varepsilon$ 为 $\varepsilon V\le0$ 的余位数，其中 $\varepsilon=\pm1$。这些位置也恰是 $\varepsilon w=-1$ 的位置，且已有的 [符号传递](Lean/ThirteenTwoOfFour.lean#L73) 给出 $\varepsilon U\le0$。由 $R$ 个单位的和为 $-4I$ 得到 [`old_count`](Lean/ThirteenOldCount.lean#L48)

$$
\boxed{2m_\varepsilon=R+4\varepsilon I}.
$$

代入 $L<16,R=4$，由 [局部内项界](Lean/ThirteenLocalFan.lean#L90) 得 $I=0$，两份外项也都为零。**每个方向恰有两处 $\varepsilon V<0$，那里 $\varepsilon U\le0$**。见 [`exact_four`](Lean/ThirteenOldCount.lean#L89)。这一结论保留了 $U=0$ 的可能，不能据此断言 $U$ 有几个零项。[原始零项与五次穿越](raw-winding.md)给出独立的方向计数式。零项两个方向的出现数之差恰为 $2I$。

## 四　两条路共用一个入口，怎样只扣一次

[`Erasable`](Lean/ThirteenErasable.lean#L43) 把入口证明抽成了三个可复用的条件。选一组外端点 $S$ 和一个依赖外端点、内点的读数 $F$。

1. 在一条对边上至多选择一端，选中的端点属于余位。
2. 若 $b\in S$，对每个适用的 $(y,a,b)$，都有 $F(b,y)=w(y,a,b)$。
3. 若一个三角面由选中外端点 $u$ 和两个内点 $y,z$ 组成，则 $F(u,y)=F(u,z)$。

把 $F$ 在未选端点处置零。逐项减去 $F(b,y)-F(a,y)$，恰好把接触 $S$ 的项变成零。跨边反向配对时，一个内点的面给出这一差，两个内点的面由条件 3 抵消。因为 $i$ 是自由分量，五圈上不留下跨边。故所删总和为零。见 [`kept_total`](Lean/ThirteenErasable.lean#L66)。

令 $C(S)$ 为 $S$ 中顶点作为有向起点的出现数。作为终点也恰好出现这么多次。条件 1 排除两端重复，故实际删去 $2C(S)$ 个非零单位。总和没变，每一符号恰好删去 $C(S)$ 个，**对 $S$ 的任意子集也成立**。由 [`erased_each_sign`](Lean/ThirteenKeptCount.lean#L98)、[`erase_budget`](Lean/ThirteenKeptCount.lean#L108)，

$$
4|I|+2C(S)\le R.
$$

现在选 $S=P_\sigma\cup P_\tau$。若第一行标出了某端点就用第一行的标记，否则用第二行的标记。两行同时标出的地方，两个标记都必须等于同一个旧校正项。选择只依赖外端点，跨相邻三角面时保持相容。见 [`erase_ports`](Lean/ThirteenErasable.lean#L49)、[`clear_local`](Lean/ThirteenEitherPort.lean#L96)。

[`port_inclusion`](Lean/ThirteenPortUnion.lean#L35) 正是在这张有重数的表上作容斥，

$$
C(S)=C(P_\sigma)+C(P_\tau)-C(P_\sigma\cap P_\tau).
$$

所以即使两条路径合并，或同一顶点沿路径被反复经过，[`union_budget`](Lean/ThirteenPortUnion.lean#L66) 仍有效。在 $L<16,R=4$ 时，$C(S)\le2$，去掉接触 $S$ 的项后，正负单位各余 $2-C(S)$ 个。见 [`after_four`](Lean/ThirteenPortUnion.lean#L72)。更一般地，当 $R\le4|I|+2$ 且存在入口时，所有表内入口必须是同一个外端点，见 [`six_port_only`](Lean/ThirteenPortUnion.lean#L85)。

## 五　如果没有预先给出四个余位

只取开头的两份记录。设 $B_*$ 为两行**都不同侧**的出现数，$O_\sigma,O_\tau$ 为外项。把原来为单翻邻行保留的标记抽为参数，取恒假。两行的势差仍可沿相邻三角面相消。若一处有任何一行同侧，初色 A 端一定是已经预留的备用入口或闲置端点，该处不再提供外项容量。见 [`levels_jump`](Lean/TwelveOuterJoint.lean#L23)、[`room_cover`](Lean/ThirteenReserve.lean#L181)、[`two_outer_cost`](Lean/ThirteenBothCost.lean#L62)。

$$
6|O_\sigma|+6|O_\tau|\le B_*\le R\le L.
$$

因此当 $L<16$ 且 $B_*<12$，即使不知道其他起点是否受阻，至少一行净量为零。若 $L\le12$ 却双向非零，必有 $L=B_*=R=12$，每一项的两端在两行中都不同侧。见 [`twelve_restricted`](Lean/ThirteenBothCost.lean#L93) 和 [`twelve_everywhere`](Lean/ThirteenBothCost.lean#L113)。这里还没用邻点沿面连通。

**再加邻点沿面连通。** 从 $p$ 沿初始 AC 路走向一个有外项事件的入口。如果某个这样的入口可以沿外部直接到达，称这行有直达路径。否则该路第一次穿过分量时，必须有一个备用入口。两行都需要备用入口时，即使它们共用端点，跨入分量的读数也迫使两次不同的出现。见 [`first_or_direct`](Lean/ThirteenFirstChange.lean#L69) 和 [`two_spares`](Lean/ThirteenTwoSpares.lean#L60)。取 $e_\sigma=[O_\sigma\ne0\land\text{无直达路径}]$，另一行同理，[`direct_budget`](Lean/ThirteenDirectBudget.lean#L55) 给出

$$
6|O_\sigma|+6|O_\tau|+2e_\sigma+2e_\tau\le L.
$$

双非零时若 $L<14$，两行都必须有直达路径。这两个入口不同，各自在另一行被另一个 AC 根接到，见 [`two_exteriors`](Lean/ThirteenTwoFamilies.lean#L34)。若把 $i$ 反向并保持外部着色，原来的直达路径仍然可走。相邻三角面的半程读数却要求它在前五次检查全部受阻时不能再通向 $p$。见 [`action_forces`](Lean/ThirteenActionFive.lean#L67)、[`direct_forces`](Lean/ThirteenDirect.lean#L37)。因此这种反向的**所有内部选择**都有前五次检查内的出口。反过来，仍受阻的相反行必在这条外部路径上出现另一个自由 BC 位的 C 到 B 变化，见 [`direct_change`](Lean/ThirteenDirect.lean#L68)。

[`two_families`](Lean/ThirteenTwoFamilies.lean#L82) 的结论是，或者至少一行净量为零，或者两行各自给出一族提前退出的选择。只翻本位得到的两份着色确实不同。拼接两行还给出两次提前退出，但未必额外产生两份不同的着色。

这个区别解释了两个十二项命题为什么没有冲突。若只检查两份相反初值，尚保留纯外项与提前退出并存的分支。若还知道第一行单翻本位后前五次检查仍全受阻，就已排除这条分支。更早的[全受阻结论](twelve-defect.md)仍然成立。这里没有推出任意多张分组图时的双重复用，一般四色证明仍未完成。

## 复核

在 `four-color/Lean` 目录执行 `python -B -X utf8 verify.py --replay`。核对逐项符号可从 [ThirteenOldUnit](Lean/ThirteenOldUnit.lean) 和 [ThirteenSlotExact](Lean/ThirteenSlotExact.lean) 开始，核对两行入口从 [ThirteenErasable](Lean/ThirteenErasable.lean) 开始。形式证明使用局部窗口的逻辑分支和整数运算，没有调用地图构型分类表。离线交互页只演示公式，不作为证明输入。
