# 四处余位中的零，和不能缩短的五次穿越

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [主文](two-halvings.md) · [十二项](twelve-defect.md) · [局部推导](local-pair.md) · [逐项符号](exact-slots.md) · [离线交互页](two-halvings.html) · [Lean 总入口](Lean/Study.lean)

> 两个交点可能复用同一段路。可否在不指定这段路的形状、长度和走法之前，先找到一个绝不能被复用消掉的整数？

这里有两个这样的量。沿对边表走，**原始零项也带着方向**，它们的正反出现数之差是两倍内项。沿分量内部走，若两向净量都非零，就能先在真实三角面上选出两个第三点，再对连接它们的**每一条**走法证明，跨过五道分界的净次数各等于一，方向由初值确定。

这两种方向有区别。第一种随有向三角面而定。第二种由同一顶点在初始和半程的记录决定。下文把连接两者的恒等式写出来。

## 一　先看四项究竟能不能都取等

沿用[两行假设](exact-slots.md)。在 [Setup](Lean/ReturnMap.lean#L26) 中，全部同边界实现至多分为两个 AD／BC 块。取同一块的两行 $\sigma,\tau$，固定所有非 BC 位，在目标 BC 位 $i$ 初值相反，其他 BC 位任意。两行均走完两轮受阻的五步，且在第十步都翻动 $i$。若某行没有翻动，它自己的净量已经为零。面表只须有向内部边相消，留下规定五圈。

在恰有一个内点 $y\in i$ 的面上，按循环次序写作 $(y,a,b)$。保留每次出现，表长为 $L$，去掉两行都同侧的位置后余 $R$ 项。沿用未扣势差的合读数加倍 $U$，旧校正项 $w$，以及计入入口的修正项 $V$。记 $I$ 为两行共用的内项，$O_\sigma,O_\tau$ 为外项，$N_\sigma=10(I+O_\sigma)$，另一行同理。问题中的奇数倍双绕数对应 $N=20k+10$。

**先固定 $R=4$，暂不限制 $L$。** 若要求非零内项，则 $|I|=1$，两项外量均为零，并且

$$
\#\{|U|=0\}=2,\qquad \#\{|U|=2\}=0,\qquad \#\{|U|=4\}=2 .
$$

两个零项都沿同一初色方向，两个绝对值四项均沿另一方向。见 [`raw_rest_four`](Lean/ThirteenRawTwelve.lean#L33)。因此，只靠四个位置来承担非零内项，原始合读数必须有两处彻底消失。与此同时，四个 $w$ 都是同号单位。不能把 $U$ 的零当成 $w$ 的零。

**再放回 $L=12$。** 这时 $16|I|\le L$ 已排除了上面的非零内项条件。现在 $I=O_\sigma=O_\tau=N_\sigma=N_\tau=0$。每种 $|U|$ 的两个方向出现数相同，四个 $w$ 都取单位绝对值，恰为两正两负。给定一个符号，恰有两处 $V$ 严格反向，那里 $U$ 同时不向指定方向贡献。见 [`raw_short_four`](Lean/ThirteenRawTwelve.lean#L50) 和 [精确符号数](Lean/ThirteenOldCount.lean#L89)。**这里不从非零内项分支借来两个零项**。仅依靠这个平衡式，还不能要求 $U$ 在零内项时必定取零。

## 二　让零也保留初色方向

按 $a,b$ 的初色区分 $+$ 和 $-$。前者为 D 到 A，后者为 A 到 D。即使 $U=0$，初色仍可读。分别把 $|U|=0,2,4$ 的余位数记为 $Z,T,F$，以下标标出方向。Lean 中 [`raw_positions`](Lean/ThirteenRawTally.lean#L36) 将每个数还原为实际出现表过滤后的长度。

设 $M(u)=[D_3(u)\lor D_4(u)]$。两行的 $M$ 相同。只在余位上称 $M=0$ 的外端点为低点。在一条对边上至多有一个低点。先按 D 到 A 读，反向时 $w,U$ 都变号。

| 外端点情形 | $w$ | $U$ |
|---|---|---|
| D 端低 | $1-2[D_5(d)]$ | $2w$ |
| A 端低 | $-1$ | $0$ |
| 两端都高 | $\pm1$ | $2w+2$ |

现在把接触任何低点的 $w$ 清掉，余下逐项值记为 $K$。在有一个外点、两个内点的相邻三角面上，清除标记沿内边不变。故被清除部分正负抵消，$\sum K=-4I$。见 [`erase_faint`](Lean/ThirteenEraseFaint.lean#L47)。

令 $A(u)$ 为低 A 端指示量，$G(u)=\phi(u)-A(u)$，其中 $\phi$ 是[原共同势](exact-slots.md)。记 $z,f$ 为本次出现属于零项、四项时的方向符号，不属于时记零。由表中三个等式逐项得到

$$
\begin{aligned}
2z &=G(a)-G(b)-K,\\
2f &=G(a)-G(b)+2(A(a)-A(b))+K.
\end{aligned}
$$

二项的两个方向分别数低 D 端位于起点和终点的出现数。对表求和，所有势差都抵消。见 [`raw_book`](Lean/ThirteenRawFront.lean#L61)、[`raw_tally`](Lean/ThirteenRawTally.lean#L73) 和 [`raw_law`](Lean/ThirteenRawZero.lean#L51)。

$$
\boxed{Z_+-Z_-=2I,\qquad T_+-T_-=0,\qquad F_+-F_-=-2I,\qquad Z+T+F=R.}
$$

第二条计数约束来自两行各自的外项。写 $S=|O_\sigma|+|O_\tau|$。取两个相互独立的符号，使两行外项相加得到 $S$。对两倍的有符号外项读数作两次不同的势差修正。

1. 在低 D 端，利用内点的同一个方向标记决定收取哪一行。跨过相邻内边时这一选择不变。逐项代价最多是接触该端点一次。见 [`lower_front`](Lean/ThirteenLowerTag.lean#L44)、[`lower_bound`](Lean/ThirteenLowerTag.lean#L94)。
2. 在两行都不同侧的区域，把初色 D 端时刻 4 和 A 端时刻 3 的 D 指示量用作势。单行读数变成 $-[M(b)=0\land D_4(a)]$。再由同一内点的标记分配给两行，只需在两行时刻 1 都为 D 的低 A 端收取代价。见 [`turn_shift`](Lean/ThirteenTurnShift.lean#L32)、[`upper_front`](Lean/ThirteenUpperTag.lean#L39)、[`upper_bound`](Lean/ThirteenUpperTag.lean#L87)。

[`support_two`](Lean/ThirteenStride.lean#L48) 将这两次逐项界分别相加。每种被收取的端点作为起点、终点各出现至少 $S$ 次。所以 $T_\pm\ge S$，$Z_\pm\ge S$，结合方向差得到

$$
Z\ge 2|I|+2S,\qquad T\ge 2S,\qquad F\ge 2|I|.
$$

所以三数 $0,N_\sigma,N_\tau$ 中，任意两个相距至多 $5Z$，而两行净量之差的绝对值还至多为 $5T$。见 [`raw_zero_net`](Lean/ThirteenRawZero.lean#L72)。若一处零项都没有，或总共只有一处，两行的内外整数都必须为零。

## 三　对方的读数怎样看见自己的净量

只保留两端都高时第二行的异侧读数 $Q_\tau$。由 [`share_face`](Lean/ThirteenHighPart.lean#L100)、[`low_stay`](Lean/ThirteenHighPart.lean#L40) 和 [`high_total`](Lean/ThirteenHighTotal.lean#L53)，删掉的是一份沿面抵消的差，总和仍为 $-2I$。

沿用[入口](exact-slots.md) $P_\sigma$。将 **$\tau$ 行的 $Q_\tau$** 按**是否接触 $\sigma$ 行的入口**分成 $Q_{\tau,\text{入}\,\sigma}$ 和 $Q_{\tau,\text{余}\,\sigma}$。相邻两面的第三点不可任意改写。对每个三角面有下式，其中 $d_\sigma$ 是第一行的外项读数，$J(u,y)=\mu_\sigma(u,y)+[P_\sigma(u)]$。

$$
Q_{\tau,\text{入}\,\sigma}(y,a,b)=2d_\sigma(a,b)+J(b,y)-J(a,y).
$$

最后两项沿相邻三角面相消。得到 [`cross_face`](Lean/ThirteenCrossFace.lean#L103) 和 [`cross_total`](Lean/ThirteenCrossTotal.lean#L36)。

$$
\sum Q_{\tau,\text{入}\,\sigma}=2O_\sigma,\qquad
\sum Q_{\tau,\text{余}\,\sigma}=-2(I+O_\sigma)=-N_\sigma/5.
$$

这给了一个直接定位办法。若第一行净量非零，在第二行中就有一个与这份净量反号的实际贡献。它的三角面不触及任一行入口，$U=\pm4$ 且 $V=U/2$。见 [`net_site`](Lean/ThirteenAntipodes.lean#L47)、[`site_info`](Lean/ThirteenNetSite.lean#L64)。

对调两行，合计得到四份和。每处 $|U|=4$ 只能给其中一份贡献绝对值 2，其余三份为零，所有其他位置均不给贡献。见 [`four_part`](Lean/ThirteenFourPart.lean#L70) 和 [`raw_four_cost`](Lean/ThirteenFourCost.lean#L67)。

$$
F\ge S+\frac{|N_\sigma|+|N_\tau|}{10}.
$$

还可用它检验另一个十二项问题。**只给 $L\le12$，不规定 $R=4$，且只给两份受阻行。** 若两行都非零，就必须 $L=R=12$ 且每一处在两行中都不同侧，$I=0$，两外项绝对值均为 1。此时 $Z=T=F=4$，每组各有两个方向为正、两个为负。见 [`raw_twelve`](Lean/ThirteenRawTwelve.lean#L66) 和[外部直达路径与两族出口](exact-slots.md)。这是必要条件。若还给相应的单翻邻行受阻，则已有[更强的排除](Lean/ThirteenLocalResult.lean#L39)。

## 四　同一个顶点，在所有受阻行中的层次

前面寻找贡献所用的两行确定后，就能为 $i$ 内每个顶点 $u$ 定义整数高度。对块中**任一**走完两轮受阻的起点 $\xi$，读取它自己的初色和半程记录。记 $B_0$ 为初色 B，$D_5$ 为半程颜色 D。第 4 步命中的顶点在半程属于 $r$ 所在 AD 根区。

| 高度 | 条件 |
|---|---|
| 0 | 第 4 步命中，且 $B_0\leftrightarrow\neg D_5$ |
| 1 | 未命中，半程 BC，初色 B |
| 2 | 未命中，半程 AD，初色 C |
| 3 | 未命中，半程 AD，初色 B |
| 4 | 未命中，半程 BC，初色 C |
| 5 | 第 4 步命中，且 $B_0\leftrightarrow D_5$ |

表中的 $0$ 和 $5$ 是由真实贡献挑出的两端。非零 $Q_\tau$ 的第三点在 $\tau$ 看来属于第 0 层，换到 $\sigma$ 恰为第 5 层。两行不能在同一点同时读到第 0 层，因为半程根区颜色相同，初色却互反。见 [`high_peak`](Lean/ThirteenNetSite.lean#L47)、[`peak_character`](Lean/ThirteenOneHeight.lean#L55)、[`peaks_apart`](Lean/ThirteenPeakStep.lean#L49)。

在两行都翻向时，初色 B 等价于第 8 时刻读 D。若一个点在第 0 层，它的任一分量内邻点仍在第 0 层或在第 1 层。这一步用到两个相邻顶点的十时刻记录，见 [`eight_b`](Lean/ThirteenOneHeight.lean#L47) 与 [`near_peak`](Lean/ThirteenPeakStep.lean#L63)。对另一行用同一论证处理第 5 层。半程 BC 点不能在这里的内部边上相邻，初色又必须沿内边交替，所以每条边的高度差绝对值至多为 1。见 [`band_step`](Lean/ThirteenPeakBand.lean#L50) 和 [`band_is_height`](Lean/ThirteenOneHeight.lean#L67)。

尤为关键的是，比较任意两份受阻记录 **不再要求冻结，也不再要求各自翻向**。[`height_one_bit`](Lean/ThirteenOneHeight.lean#L88) 证明

$$
h_\xi(u)=
\begin{cases}
h_\sigma(u)& \xi_i=\sigma_i,\\
5-h_\sigma(u)& \xi_i\ne\sigma_i .
\end{cases}
$$

证明只用半程分组相同、第 4 步命中区域相同、命中区域的半程颜色固定，以及分量初色只由本位决定。其他位虽然能改变十时刻记录中的某些读数，却不能单独移动一个顶点的层次。

## 五　先选定端点，再量化所有走法

[`fixed_ends`](Lean/ThirteenEndPaths.lean#L61) 先从两份非零净量得到实际的两个三角面和它们各自的内点 $y,z$。在 $\sigma$ 看来，$y$ 位于 0 层，$z$ 位于 5 层。取任一从 $y$ 到 $z$ 的分量内走法，允许重走。对 $k=0,1,2,3,4$，按步累加

$$
[h(w)>k]-[h(u)>k],\qquad u\longrightarrow w.
$$

因为一步最多跨一层，这正是上穿 $k$ 到 $k+1$ 的次数减去下穿次数。沿整条路相加只留下终点和起点，因此五个整数全部为 $+1$。改看其他受阻行，五个数同号保持或全部取反，长度总不小于 5。见 [`end_paths`](Lean/ThirteenEndPaths.lean#L79)。两段路共用边只会让正反穿越相消，不能取消端点强制的净穿越。

每条路上还可以**先选定一条**跨 2、3 层的边 $uw$。对所有受阻行同时成立的是，半程 $y,z$ 连到 $r$，而 $u,w$ 在同一个 AD 分量，不能连到 $y,z$，且两个顶点的 $H$ 都取 1。见 [`middlePair`](Lean/ThirteenMiddlePair.lean#L31) 和 [`central_edge`](Lean/ThirteenMiddlePair.lean#L52)。这条边可以随路改变，不能据此声称所有路必经同一条边。这里说的是分量内部的走法，未假定整条 BD 阻挡路都在分量里。

## 六　把单个必要条件带回全部初值

将上述端点、路径和中央边的共同存在记为 [`hasSpan`](Lean/ThirteenQuietSides.lean#L32)。若在分量中任意两点总有少于五步的内部走法，或在某一受阻行中找不到两个 $H=1$ 点相邻，就不具备这个性质。见 [`no_short_join`](Lean/ThirteenQuietSides.lean#L46)、[`no_middle_join`](Lean/ThirteenQuietSides.lean#L54)。

给定任意非 BC 初值，可以同时给所有不具备这个性质的位指定方向。其余 BC 位任意改变，只要那一行受阻，这些位的净量就都为零。见 [`quiet_side`](Lean/ThirteenQuietSides.lean#L62)、[`all_quiet_sides`](Lean/ThirteenQuietSides.lean#L76) 和 [`no_span_exit`](Lean/ThirteenQuietSides.lean#L88)。

再用[缩小切片](Lean/ThirteenFinish.lean#L25)的办法。若给定的 BC 切片没有出口，[`span_slice`](Lean/ThirteenSpanSlice.lean#L38) 给出同一个非空剩余位集及一份固定其余位的初值。

- 这个子切片的每行都受阻，且至少有一个剩余位承担奇数倍双绕数。子切片外被冻结的 BC 位不承担奇数倍双绕数。
- 每一剩余位都有六层分离结构，该位的两个方向各有见证，均取自这个子切片。不同位的见证未必是同一行。
- 再给邻点沿面连通，每一剩余位至少有 16 个对边出现位置。若还有三角形生成闭路，且连相邻 AD 单翻的五步出口都没有，那么可达外区最大的每一剩余位至少有 18 个位置。见 [`long_span_slice`](Lean/ThirteenSpanSlice.lean#L74)。

于是只要求**具备六层分离结构的位**表长都小于 18，就能得到这个切片或它的相邻 AD 出口。其余位没有长度限制。见 [`slice_from_paths`](Lean/ThirteenSpanSlice.lean#L108)。这里仍未排除任意长分量都具有该结构的可能。以上局部推导沿用至多两块的设定，与[不限制表长的两块证明](two-halvings.md)使用不同的入口条件。更一般的三块及以上情形尚未解决。

## 复核

在 `four-color/Lean` 中执行 `python -B -X utf8 verify.py --replay`。[`raw_law`](Lean/ThirteenRawZero.lean#L51)、[`cross_total`](Lean/ThirteenCrossTotal.lean#L36)、[`height_one_bit`](Lean/ThirteenOneHeight.lean#L88) 和 [`span_slice`](Lean/ThirteenSpanSlice.lean#L38) 分别是原始计数、跨行读数、共用层次与同时选向的入口。证明中有局部逻辑分支和整数推理，无需地图分类表或外部搜索结果。交互页只展示公式。
