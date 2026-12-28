# 从十二项的四处余量，到五边界上的两个单位

**星汉计划 · 观测与四色 · 第十三次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [上一轮](paired-winding.md) · [十二项推导](twelve-defect.md) · [四处余位与两份出口](local-pair.md) · [精确计数](exact-slots.md) · [原始零项与五次穿越](raw-winding.md) · [同一个自由位](same-bit.md) · [两处交点](contacts.md) · [十二次接触面](star-flux.md) · [六邻点与必经点](fan-order.md) · [两侧换根](reverse-roots.md) · [两列次序与六格矛盾](fan-contradiction.md) · [AD 位与十级圈](ad-wall.md) · [内表与四相回返](inner-turn.md) · [控制位回返与五道切口](ad-return.md) · [十五步出口](fifteen.md) · [跨组边与外邻点配对](cross-forest.md) · [任意长点列](strip-order.md) · [邻边净次数](integer-shore.md) · [单边排除](single-edge.md) · [多入口守恒](many-entrances.md) · [最短面表](minimal-surface.md) · [逐面单位](unit-faces.md) · [交接点同步](gate-sync.md) · [全行同步](all-rows.md) · [表内通路](visible-paths.md) · [邻边相连](active-links.md) · [六圈](six-cycle.md) · [二选一](two-options.md) · [三点控制](small-control.md) · [隐藏路径](hidden-paths.md) · [表内外回返](table-core.md) · [整数剥面](integer-disc.md) · [可见分组](visible-masks.md) · [跨表比较](compare-tables.md) · [非分离圈](peripheral.md) · [五轮构造](wheel-table.md) · [公共边](ring-intersections.md) · [两行检验](integer-tests.md) · [补弦与子式](chord-minors.md) · [同表归约](real-reduction.md) · [一步单行](three-views.md) · [十四步](fourteen-clock.md) · [错开两步](two-windows.md) · [连续三席](three-seats.md) · [六个起点](six-starts.md) · [同一张面](three-gap.md) · [严格增长](block-growth.md) · [连续四席](four-seats.md) · [定量出口](quarter.md) · [改进到三分之一](third.md) · [离线交互页](two-halvings.html) · [Lean 总入口](Lean/Study.lean) · [声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv)

> 两个 AC 根区各自碰到了 BD 阻挡路。若路段合并、折返，甚至同一顶点一次又一次被用到，究竟还剩几份可以独立选择的记录？

先说这次得到的几个答案。

- **十二项已排除双向非零。** 沿用上一轮两块设定、有向三角面和邻点沿面连通，冻结非 BC 自由位。两份相反初值及各自只翻本位的起点均受阻时，若两份净量都非零，对边表至少有 **16 项**。见[专篇](twelve-defect.md)和 [`local_sixteen`](Lean/ThirteenLocalResult.lean#L39)。若专看十二项里的四个余位，两行受阻且都翻向就已足够，两份净量都为零。[四个旧校正项都取单位绝对值，恰有两正两负](exact-slots.md)。任取一个符号，恰有两处的修正读数严格反向，这两处的原始合读数也不向该方向贡献。见 [`exact_four`](Lean/ThirteenOldCount.lean#L89)。若只限余位为四且内项非零，原始合读数恰有两处为零。放回十二项条件时内项已经为零。见[零项与五次穿越](raw-winding.md)。
- **至多两块时，长度限制可以全部去掉。** 对同一个五边界，若所有合法实现至多有两张 AD／BC 分组图，且有向三角面的内部边可成对抵消，只留下这个五边界，就能得到五邻点双重复用。这里不需要邻点沿面连通，也不需要给所有闭路提供填充。见 [`two_masks_double`](Lean/ThirteenSealAll.lean#L205)。
- **至多两块时，至少三分之一的起点能在前五次检查内退出。** 等大两块时至少一半，大小比至少四比一时至少五分之三。总比例若为三分之一，必是二比一。大块的同一个自由分量决定两向和提前退出，带符号容斥响应只剩两个非零频率。见[单块估计](quarter.md)、[四列同时比较](third.md)。
- **不限制块数时，任意两块之间必须丢失一种可行的单点读数，否则也能双重复用。** 在无双重复用的反设下，任何两块合计至多占全部实现的 $3/4$。恰好三块时，大小只能是 $2:1:1$，还有同一个自由分量同时决定来向与去向。见 [`pair_double`](Lean/ThirteenSealAll.lean#L149)、[`quarter_out`](Lean/ThirteenGap.lean#L126) 与[补充推导](same-bit.md)。

- **恰有三块，且控制位属于 BC 时，至少需要十二次接触面。若邻点沿面连通，则至少十四次。** 这里连含两个控制点的面也计入。取等时，面表恰好出现两个控制点，两点各有六次 AD 入口。反设取等且邻点沿面连通，分量恰为一条边。两端各有六个不同的外邻点。只翻这一位时，公共 A 邻点换根。AC 接根路和 BD 阻挡路分别经过当行 C 端和 B 端。[倒退一步后，公共 D 邻点也换根](reverse-roots.md)。[两列次序与六格矛盾](fan-contradiction.md)证明这些要求冲突，且面数为偶数，见 [`three_fourteen`](Lean/ThirteenFanResult.lean#L85)。前述步骤见[六邻点与必经点](fan-order.md)、[三块接触面专篇](star-flux.md)、[`three_stars`](Lean/ThirteenStarResult.lean#L78) 和 [`single_edge`](Lean/ThirteenStarTwo.lean#L118)。
- **恰有三块，且控制位属于 AD 时，在闭走可由三角形生成的条件下，另一个自由 BC 分量把它与五圈隔开。** 同一张边表任意拆成简单圈，两小块各有一条正读数圈，至少经过十个不同的真实顶点。每道切口的有向净次数相同。见[AD 分隔与十级圈](ad-wall.md)、[`joint_wall`](Lean/ThirteenAdJoint.lean#L69) 和 [`three_tracked`](Lean/ThirteenAdResult.lean#L65)。
- **恰有三块且三角形生成闭走时，存在同一个自由 BC 位，在大块每一份实现中十步后翻向。** 全部实现分成四个等重相位，每五步前进一相。AD 控制分支的两种极性在内表上各有一个净单位，每个小块中非零项的第三点共用同一个自由位。见[内表与四相回返](inner-turn.md)、[`three_clock`](Lean/ThirteenInnerClock.lean#L83)、[`one_middle`](Lean/ThirteenInnerUnique.lean#L69) 和 [`three_split`](Lean/ThirteenInnerResult.lean#L68)。
- **AD 控制位十步后必须保持原向。** 每个小块各有一个自由 BC 位十步后逐行翻向。两接点间存在有支撑的路，每条这样的路在五道切口上都有相同的奇数净量。见[控制位回返与五道切口](ad-return.md)、[`fixed_return`](Lean/ThirteenPathReturn.lean#L58)、[`route`](Lean/ThirteenPathResult.lean#L56)、[`three_paths`](Lean/ThirteenPathResult.lean#L87)。

- **相隔五步的两个十步窗口，不能都全程受阻又都回到原分组。** 见[十五步出口](fifteen.md)、[`fifteen_exit`](Lean/ThirteenSignalFlight.lean#L83)。在任意多块中，十步全受阻且分组回返的起点数 $H$、前五步已有出口的起点数 $E$ 与总数 $N$ 满足 $2H+E\le N$。见 [`ten_bound`](Lean/ThirteenSignalCount.lean#L85)。与上一条的 AD 同向回返合并，在有向三角面及闭走由三角形生成的条件下，三块反设只剩 BC 控制，且 $2H=N$。见 [`three_BC`](Lean/ThirteenSignalResult.lean#L87)、[`half_ten`](Lean/ThirteenSignalHalf.lean#L60)。

- **在有向三角面及三角形生成闭走等条件下，占一半的块每行恰用完 $2n-5$ 条跨组边。** 这里仍反设无双重复用，$n$ 为支撑表长。单翻 BC 自由位会强迫部分双色路经过其原 C 侧。四行容斥在任意相邻的自由 AD 与 BC 分量之间给出端色对角和相等。只交换一条边两端的 B、C 时，还得到四套外邻点配对，AC 层在接合两根后配对。见[专篇](cross-forest.md)、[`three_forests`](Lean/ThirteenCrossPanel.lean#L80)、[`mixed_zero`](Lean/ThirteenCrossMixed.lean#L81)、[`fork_through`](Lean/ThirteenCrossGate.lean#L42) 和 [`split_exact`](Lean/ThirteenCrossSingle.lean#L80)。
- **单边两端的简单外邻点列若分别共用首尾，四套配对逐位同步。** 只要求 A、D 交替，没有长度上限。将初色固定的两列放回实际十步过程，第一帧和第七帧的例外各自至多出现一次，两批之间的对应位置同读且颜色互补。见[专篇](strip-order.md)、[`align_strips`](Lean/ThirteenOrderSites.lean#L53)、[`Sole.line_law`](Lean/ThirteenOrderResult.lean#L48)。
- **一条外邻边的非零净次数足以推出两列的存在。** 若该边初色固定，则对应的另一端邻边在选择读数见证以前就能确定。第一帧和第七帧的两次同读与带符号净次数同时反号，见[专篇](integer-shore.md)、[`Sole.count_iff`](Lean/ThirteenStreamResult.lean#L61)。
- **单边控制不可能，接触面数没有上限假设。** 从总环量 2 找到一条双时刻同读、净次数非零的邻边。两端的读数与反号却要求其净次数为零。三块反设中，在三角形生成闭走等条件下，控制分量至少有三个点。若每块所有外侧、逐行翻向的自由 BC 分量都至多两个点，即有五邻点双重复用。见[证明](single-edge.md)、[`Sole.impossible`](Lean/ThirteenPulseExclude.lean#L73)、[`three_extended`](Lean/ThirteenPulseResult.lean#L71)、[`small_BC_double`](Lean/ThirteenPulseResult.lean#L90)。
- **多入口时，先按外部连通块取净量。** 每个控制点的外邻边净次数由其余控制点合计反号承担。删任一点后仍连通时，在每一份实现的每一种固定分组下，回应位置唯一，净次数逐值反号。见[证明](many-entrances.md)、[`other_flux`](Lean/ThirteenBoundaryRead.lean#L73)、[`distinct_counters`](Lean/ThirteenBoundaryResult.lean#L55)、[`exact_counter`](Lean/ThirteenBoundaryExact.lean#L80)。
- **用一张最短面表，去掉删点连通的限制。** 固定行、固定外部分组后，每个非零位置有唯一非零回应，再配一次回到原来的三个顶点。见[证明](minimal-surface.md)、[`paired`](Lean/ThirteenSurgeryPair.lean#L70)、[`paired_back`](Lean/ThirteenSurgeryResult.lean#L51)、[`three_paired`](Lean/ThirteenSurgeryResult.lean#L75)。
- **[逐面单位](unit-faces.md)与[交接点同步](gate-sync.md)。** 最短表每张实际面正向恰好一个净单位。改配至少涉及四条物理对边。若同色交接点各至多两个，则两种分组与整翻前后同步。见 [`positive_face`](Lean/ThirteenCorePositive.lean#L50)、[`moves.four_edges`](Lean/ThirteenCoreFour.lean#L75)、[`mates.four_layers`](Lean/ThirteenBridgeUniform.lean#L75)。
- **[全行同步](all-rows.md)与[表内通路](visible-paths.md)。** 一行中同色交接点各至多两个，便能确定所有行的回应面。实边若跨组且两端可见，就必在原表中出现。见 [`mates.all_rows`](Lean/ThirteenInterfaceGlobal.lean#L51)、[`cross_on_table`](Lean/ThirteenSupportCross.lean#L52)、[`jump.visible`](Lean/ThirteenSupportCross.lean#L73)。
- **[顶点周围的相连性](active-links.md)、[六圈](six-cycle.md)与[二选一](two-options.md)。** 改配要求至少六个端点和六条余边。取等时，同一六圈上只有两种同步选择，永久分开的两对在每份实现中都有两种分组的内路。见 [`support_links`](Lean/ThirteenLinkageSurface.lean#L78)、[`activeSix.edges`](Lean/ThirteenVisibleEdges.lean#L64)、[`moves.switched`](Lean/ThirteenSplitResult.lean#L59)。
- **[三点控制](small-control.md)与[表内外回返](table-core.md)。** 六边或六端点界下，表内至多三名控制点就排除改配。对任意平面五圈最短表，[可见邻点连通](hidden-paths.md)，表内根可达性和任意轮十时刻记录逐点保留，见 [`matchOn.ten`](Lean/ThirteenTableCoreRounds.lean#L50)。
- **[整数剥面](integer-disc.md)与[可见分组](visible-masks.md)。** 最短表内至多两种分组就能推出双重复用，见 [`visible_double`](Lean/ThirteenObservedTwo.lean#L59)。三块反设中的原控制分量在每张最短表上都能认出，见 [`focus_control`](Lean/ThirteenFibreControl.lean#L74)、[`large_on`](Lean/ThirteenFibreLarge.lean#L64)。
- **[跨表比较](compare-tables.md)和[五轮构造](wheel-table.md)。** [`trace_min`](Lean/ThirteenCompareTrace.lean#L52) 对任意标记比较对边次数。[`test_at`](Lean/ThirteenPeripheryTest.lean#L35) 允许三路复用后按实边抵消。[`automatic_geometry`](Lean/ThirteenFillRimResult.lean#L30) 在临界平面图的非分离无弦圈全为三角形时直接构造五轮和面表。
- **[实图与最短表归约](real-reduction.md)。** [`planar_chord`](Lean/ThirteenObstructionResult.lean#L45) 在禁子式定义下证明非分离无弦圈的补弦性质，[`complete`](Lean/ThirteenCompletionTake.lean#L41) 将一般反例归约到满足三角形条件的临界图。[`four_iff_exit`](Lean/ThirteenCompletionResult.lean#L55) 将一般四色等价归到同一张面表上五个起读位置各有至少三种实际分组的五轮出口。仍须证明出口。
- **[连续三席与四种分组](three-seats.md)。** [`incompatible`](Lean/ThirteenWindowsResult.lean#L32) 证明错开四步的两个窗口不能一边恢复 D 集而另一边恢复分组。[`at_most_one`](Lean/ThirteenOverlapsResult.lean#L63) 证明同一轨道上连续三次起读至多一次十步后分组复原。[`four_iff_rich`](Lean/ThirteenNeighborResult.lean#L68) 又将一般目标等价归约到五圈连续三席各有四种真实分组时的出口问题。
- **[连续四席与半数界](four-seats.md)。** [`witness`](Lean/ThirteenStitchedResult.lean#L57) 在一张非零面上选出可跨实现复用的顶点。[`growth`](Lean/ThirteenMassClockResult.lean#L51) 证明十步后整块回返，第三步又整批进入同一块时，后者严格更大。[`single_half`](Lean/ThirteenGateClockResult.lean#L74) 排除两处同时出现半数块，[`four_iff_wide`](Lean/ThirteenFourSeatsResult.lean#L70) 给出更强的等价归约。

**一般四色证明仍未完成。** 三块中的 BC 控制及更多分组尚未排除。[后续归约](real-reduction.md)已从一般反设推出最短三角面表、三角形生成与邻点连通。它允许先取子式或补弦，后续换色证明则固定最终选定的同一张图。

## 一　先定下“同一张图”是什么意思

从一个有限支撑的删点图 $H=G-v$ 出发，$v$ 的五个邻点依次是 $p,q,r,s,t$，五条圈边都在。用项目的 [Wheel](Lean/Fixed.lean#L21) 固定这五个物理位置和原图的平面性条件。从一份合法着色开始，相对色名依次是

$$
A,\quad B,\quad A,\quad C,\quad D.
$$

这个次序很重要。重复的是 $p,r$ 的 A。先把 $B,C$ 置于同一个第一位，把 $A,D$ 置于另一个第一位。这个二分是整个讨论的投影方向。以下的“块”始终相对于这一方向。

**一个实现**是一份实际的合法四着色。比较实现时，五点以及有限支撑外的取值固定。**一张分组图**是每个顶点属于 AD 还是 BC 的全部读数。**一个块**是给出同一张分组图的所有实现。同组边两端必取相反的颜色，所以每个同组连通分量要么被固定点钉住，要么恰好有两个朝向。后一类分量的朝向彼此独立，形成一组布尔坐标。见 [BitFiber](Lean/BitFiber.lean)、[Panel](Lean/ThirteenPanel.lean)。

[双重复用](Lean/Reduction.lean#L277)要求在删点图上找到一份合法着色，五个邻点合计至多用三色，从而给 $v$ 留出一个颜色。**最终允许换掉边界着色。** 固定五点是观察一批起点的办法。若要求最终仍读作 $A,B,A,C,D$，那就已经把出口封死了。

几何输入可以精确地读成下面一句话。

> 对实际边赋反对称整数权。若每个实际三角形的有向和为零，那么沿 $p,q,r,s,t,p$ 的和也为零。

代码称它为 `RimLaw`。一份[有向三角面表](Lean/ReturnFlux.lean#L17)足以证明它。将每个面的三条边相加，内边按正反重数抵消，重复出现的顶点和边一概保留。另一种充分条件是所有闭走法的整数边链都能由三角形生成。见 [`surface_rim`](Lean/ThirteenSealAll.lean#L120) 与 [`span_rim`](Lean/ThirteenSealAll.lean#L132)。下文只在最后把局部和推到外圈时使用这条边界规律。对几何上不同根路的分离，另用 `Wheel` 的平面条件。

## 二　五步之间，允许谁为谁作证

沿用[固定底图上的换色](Lean/Fixed.lean)。每一步都在当前着色中重找双色连通分量。若能腾出一个颜色就结束。否则从当前的 $p$ 所在的 AC 分量交换 A 和 C，移动读数起点、重新对齐色名。五步后位置复原，经过色名对齐得到同一固定边界上的新实现 $F(c)$。$F(c)$ 的内部颜色可以改变。

反设没有双重复用。所有这些步骤就都能继续，$F$ 在固定边界的全体实现上保持合法且为单射。有限性使它也是满射。任何一轮都用同一张图，十步也有一条连续记录。见 [`stuck`](Lean/ThirteenPanel.lean#L52)、[`send_legal`](Lean/ThirteenSample.lean#L67)、[`send_inj`](Lean/ThirteenSample.lean#L73)、[`open_time`](Lean/ThirteenPartner.lean#L47)。

任选两块 $P,Q$，暂时允许还有别的块。只看真正从 $P$ 落进 $Q$ 的五步过程。称这个方向**逐点覆盖**，是指每个位置 $u$ 都满足

$$
\begin{aligned}
\{c(u)\mid c\in P,\ F(c)\in Q\} &= \{c(u)\mid c\in P\},\\
\{F(c)(u)\mid c\in P,\ F(c)\in Q\} &= \{d(u)\mid d\in Q\}.
\end{aligned}
$$

从 $Q$ 回到 $P$ 再要求一次这个条件。代码见 [active、projects、partner](Lean/ThirteenPartner.lean)。这里没有要求每行都落到对方，也没有要求两个方向选用同一对见证。量词的区别正是本轮的关键。

1. 给定顶点与一种可能色，可以专门挑一份见证。
2. 一旦挑定，同一条边的另一端、同一张面的第三点、各个时刻都只能读这份见证。
3. 只有某件事对这一方向的每一份见证都成立时，才能把它带进另一次选择。

若全部实现至多分两块，旧的[端点丢失引理](Lean/TwinEndpoint.lean#L59)说明五步必离开起点块。满射性迫使两个块整块互换，逐点覆盖随之成立。若起初只有一块，离开这块本身就已经矛盾。见 [`all_mid`](Lean/ThirteenSealAll.lean#L176)、[`projects`](Lean/ThirteenSealAll.lean#L184)、[`rim_double`](Lean/ThirteenSealAll.lean#L194)。

## 三　把路径留下的约束读到一个顶点上

每一块、每一个实际顶点只记五个命题，分别是 A、B、C、D 能否出现，以及能否从 $r$ 走到这里。最后一问只许经由 AD 点和自由 BC 点。用 $S$ 表示这条路存在。一个固定 BC 点挡住这条路。

这个定义给出三条空间规则。

- 相邻且同组时，两个取色集合逐色互换。比如 AD 边的一端能取 A，另一端在同一份实现中就取 D，反向也成立。相邻且均可通行时，两端的 $S$ 相同。每张三角面必须同时有 AD 与 BC，见 [`frame_link`](Lean/ThirteenPanel.lean#L298)、[`frame_mixed`](Lean/ThirteenPanel.lean#L313)。
- 在受阻起点中，$q$ 到 $s$ 的 BC 阻挡路上所有点都钉住。$r$ 到 $t$ 的可通行路径若存在，就与这条路平面相交又逐点不相交。故 $S(r)$ 真，$S(t)$ 假，$t,p$ 相邻还给出 $S(p)$ 假。见 [`locked_bc_path`](Lean/ThirteenPanel.lean#L133)、[`rim_barrier`](Lean/ThirteenPanel.lean#L148)、[`pin_banks`](Lean/ThirteenSealAll.lean#L44)。
- 在支撑内，一个 AD 点确实与 $r$ 同属 AD 分量，当且仅当它满足 $S$ 且自身颜色钉住。理由是钉住的 AD 分量必须接到某个 AD 边界点。可通行性排除了 $p,t$，只剩 $r$。见 [`pinned_to_r`](Lean/ThirteenPanel.lean#L203)、[`frame_root`](Lean/ThirteenPanel.lean#L294)。

把最后这个判据记为 $R$。在一次从 $P$ 到 $Q$ 的五步过程中，时刻 4 的根分量命中与否，恰好由 **$Q$ 这一块**的 $R$ 决定。于是可以从 $Q$ 的单点取色反读时刻 4，见 [`mid_root`](Lean/ThirteenPartner.lean#L137)、[`four_read`](Lean/ThirteenPartner.lean#L174)。

| 时刻 5 的相对色 | 时刻 4 的相对色 |
|---|---|
| A | $R$ 成立时为 A，其余为 C |
| D | $R$ 成立时为 C，其余为 A |
| B | D |
| C | B |

这张表与逐点覆盖合起来，能精确恢复每个顶点在这批过程的时刻 0 和时刻 4 的取色集合。两个时刻间仍然有相关性，不能把两列直接相乘。

### 三种必须留在同一份见证里的推理

令 $D_0$ 表示顶点在时刻 0 读到 D，其他下标同理。

**同点。** $D_0\iff C_2$，$C_4\iff D_2$，所以同一个顶点在同一次换色中不可能同时满足 $D_0,C_4$。如果 $D_0$ 有一份见证，时刻 4 至少有一种可行色不是 C。见 [`first_pair`](Lean/ThirteenDuet.lean#L30)、[`second_pair`](Lean/ThirteenDuet.lean#L33)、[`frame_disjoint`](Lean/ThirteenDuet.lean#L113)。

**同边。** 一端若在时刻 0 属于 AC，时刻 4 属于 BC，时刻 1 必为 A。一端若在时刻 0 属于 BD，时刻 4 属于 AD，时刻 3 必为 A。相邻两点不能在同一时刻都为 A。比如第一对条件在左端对全部见证都成立，右端某份见证取到 AC，那么这份见证的右端在时刻 4 必属于 AD。见 [`early_late_one`](Lean/ThirteenDuet.lean#L36)、[`early_late_three`](Lean/ThirteenDuet.lean#L49)、[`frame_exclude`](Lean/ThirteenDuet.lean#L92)。

**同面。** 时刻 2 的三个顶点颜色两两不同。至少有一个点取 C 或 D。若两个点都根本不能满足 $D_0$ 或 $C_4$，第三点在每一份实现中就必须满足这两件事之一。这能把它在一个时刻的取色可能性传递到另一个时刻。见 [`view_witness`](Lean/ThirteenDuet.lean#L139)。

交换 $P,Q$ 再作一次。[`view_triangle`](Lean/ThirteenDuet.lean#L184) 把这些从真实着色得到的条件打包成 [ViewPair.triangle](Lean/ThirteenFrame.lean)。此后可以暂时放下路径，证明一个只依赖这些命题的局部引理。

## 四　一种能沿面延续的整数边权

### 先给读者一个可以手推的面

设 $z$ 是 $r,s$ 的公共邻点。两块中 $r,s$ 都固定为 A、C，所以 $z$ 只能为 B 或 D。若为 B，它和 $s$ 同属 BC 而被钉住。若为 D，它与 $r$ 同属 AD，也被钉住且满足 $R$。

两块中 $r,s$ 在时刻 0 都不取 D。按上表，时刻 4 它们分别取 A、B，都不取 C。故时刻 2 的 C 或 D 必须由 $z$ 承担。由同点互斥，$z$ 恰有一件事成立，即 $D_0$ 或 $C_4$。在 $z$ 的两个选择中，$C_4$ 又恰好对应 $D_5$。结论是 $z$ 必须在 B、D 间互换。

现在把这个延续关系写成能在整张图上求和的形式。下面的大小写是编码，尤其小写字母没有独立的第五种颜色。

| 符号 | 在一个块中的含义 |
|---|---|
| `A`、`D` | 颜色固定为相应大写色，且 $S$ 假 |
| `B`、`C` | 颜色固定为相应大写色 |
| `a` | $S$ 真且固定为 A，或 $S$ 真且是自由 BC |
| `d` | $S$ 真且固定为 D，或 $S$ 假且是自由 BC |
| 空位 | 自由 AD，不命中下方的任何一个二字串 |

顶点先写 $P$ 中的符号，再写 $Q$ 中的符号，得到一个二字串。`Bd` 就是前一段中 $z$ 的一种情形。交换一个串的先后次序记为上标 $*$。

定义有向关系 $M(u,v)$。当且仅当下表有一行同时接纳起点和终点，就记一次。即使多行接纳，仍只记一次。

| 规则 | 起点串 | 终点串 |
|---|---|---|
| 1 | `BC CA aC dB aa` | `BA DB CC CD aA aD` |
| 2 | 起点串的 $*$ 在第 1 行左列 | 终点串的 $*$ 在第 1 行右列 |
| 3 | `BC CB DD dd` | `AA Dd dD` |
| 4 | `Aa aA Cd dC` | `BD DB` |

令整数边权为

$$
W(u,v)=\mathbf{1}_{M(u,v)}-\mathbf{1}_{M(v,u)}.
$$

在刚才的面上，$r,s$ 的串是 `aa`、`CC`，$z$ 是 `Bd` 或 `dB`。所以 $M(r,s)$ 和 $M(z,s)$ 成立。绕 $r,s,z,r$ 一圈，边权依次是 $+1,-1,0$。即使 $z$ 被很多不同路径使用，这个面也只查这三个顶点。

### 从任意一张面推到整张图

局部引理 [`follow`](Lean/ThirteenFrame.lean#L269) 的完整结论如下。对满足 `triangle` 的任意有序三点 $u,v,z$，只要 $M(u,v)$ 成立，就有

$$
\begin{aligned}
&M(u,z)\ \text{与}\ M(z,v)\ \text{恰有一项成立},\\
&\neg M(v,u),\qquad \neg M(v,z),\qquad \neg M(z,u).
\end{aligned}
$$

所以每一张面上，若有一条边被计入，就恰有一个反向贡献把它抵消。没有有向关系时三条边权都为零。循环变换和反向读面给出 [`flat_index`](Lean/ThirteenSealAll.lean#L85)

$$
W(u,v)+W(v,z)+W(z,u)=0.
$$

外圈的五个串为 `AA BB aa CC DD`。按 $p,q,r,s,t,p$ 读，五项依次是 $0,0,1,0,1$。这就是 [`sector_rim`](Lean/ThirteenSealAll.lean#L58) 中的整数 **2**。同一条边在两张面上使用相同的端点串，反向只改变符号。于是逐面相加给出外圈和 **0**，矛盾。两块逐点双向覆盖足以推出双重复用。

**这个 2 有自己的定义。** 它来自两块取色集合的有向边权。十时刻绕数的总量也为 2，二者在本轮是两条独立推导，没有假设它们逐边相等。能迁移的是保留符号、抵消内部贡献、最后只读边界的求和办法。

## 五　把丢失一种颜色变成数量界

现在放开块数限制，仍反设没有双重复用。固定边界的所有合法实现组成一个有限集合，大小记 $N$，每个不同实现各计一次。下文分母是**实现数**，并非分组图数。

**第一步，找一处永远翻向的真实位置。** 取 $p,q$ 的公共邻点 $h$。有向面表直接提供它。甚至只用 `RimLaw` 就够了，若没有这样的点，只对 $pq$ 给 $+1$、对 $qp$ 给 $-1$，所有三角形上都闭合，外圈却为 1。见 [`pq`](Lean/ThirteenSample.lean#L28)。

$h$ 只能取 C 或 D。[五步的第三次交换](Lean/EarlyRun.lean#L284)说明 $h$ 初色 D 当且仅当五步后为 C，所以在每次实际换色中 C、D 互换。$h$ 的第一位给所有实现二分，$F$ 交换两侧，故两侧各有 $N/2$ 份。一个块完全在一侧。见 [`pq_switch`](Lean/ThirteenSample.lean#L78)、[`pq_flip`](Lean/ThirteenSample.lean#L97)、[`bound`](Lean/ThirteenSample.lean#L239)。

**第二步，任取两块。** 设 $P,Q$ 分别有 $m,n$ 份实现。[`pair_gap`](Lean/ThirteenGap.lean#L46) 说明在某一时间方向，某一端的某个顶点有一种原本能取得的颜色，无法出现在这两个块之间的任何一次五步连接上。若来回至少各有一次连接，这个顶点还必须在内部，见 [`internal`](Lean/ThirteenGap.lean#L56)。

在一个块里，一种可行的顶点颜色要么固定，要么由一个自由位控制。因而有这种颜色的实现至少占该块的一半。[`large_slice`](Lean/ThirteenSample.lean#L169) 用翻转布尔坐标给出了单射证明。这一半指整批实现，不要求不同顶点的事件独立。

**第三步，把不相交的两批实现放在同一侧。** 若 $P,Q$ 同侧，直接有 $m+n\le N/2$。若异侧，举缺失发生在 $P$ 端的两种情况。

| 缺失方向 | 可以互不重复地放在一起的两批实现 |
|---|---|
| 从 $P$ 出发到不了 $Q$ | $Q$ 的全部实现，外加 $P$ 中取到缺失颜色的那些实现的五步像 |
| 从 $Q$ 出发到不了 $P$ 的指定颜色 | $Q$ 的全部五步像，外加 $P$ 中取到缺失颜色的那些实现 |

利用 $F$ 单射，两种情况都有 $n+m/2\le N/2$。若缺失发生在 $Q$ 端就交换 $m,n$。所以 [`pair_mass`](Lean/ThirteenGap.lean#L103) 给出

$$
2m\le N,\qquad 2n\le N,\qquad m+n+\min(m,n)\le N.
$$

令 $m\ge n$。把 $m+2n\le N$ 乘二，再加 $2m\le N$，得到

$$
\boxed{4(m+n)\le 3N}.
$$

两块等大时直接得到 $3m\le N$。这给出一个可以单独使用的判据，只要任意两块的实现数违反上述界，就能推出双重复用，见 [`quarter_out`](Lean/ThirteenGap.lean#L126)、[`pair_density_exit`](Lean/ThirteenGap.lean#L138)。

## 六　等号强迫一整批实现使用同一个自由位

若 $4(m+n)=3N$ 且 $m\ge n$，上节两个不等式都必须取等。因此 $m=N/2$、$n=N/4$。大块 $P$ 占满一侧。另一侧的每份实现都有唯一来自 $P$ 的前驱，下一步也都回到 $P$。见 [`exhaust`](Lean/ThirteenCritical.lean#L26)、[`cell_other`](Lean/ThirteenCritical.lean#L42)。

缺失若在小块一端，会要求 $2m+n\le N$，已经不可能。故缺失只能在大块一端。设它发生在从 $P$ 出发这一方向。某一点取指定颜色的至少 $m/2$ 份实现，五步像都在 $Q$ 外。对侧扣除 $Q$ 后恰好只剩 $m/2$ 个位置。于是这批像填满全部余位，任何其他实现都不能再落到 $Q$ 外。缺失发生在另一时间方向时，用前驱作同样的论证。

该点在 $P$ 中无法固定为这一个颜色，否则会丢失整块。读取它的颜色恰好等价于读取它所在自由分量的一个布尔位。[`critical_door`](Lean/ThirteenCritical.lean#L86) 和 [`quarter_either`](Lean/ThirteenCritical.lean#L187) 因此给出**一个实际自由分量** $j$ 和一个方向 $b$，使下面两式至少有一式成立，对每个大块起点 $\sigma$ 都有效。

$$
\begin{aligned}
F(c_\sigma)\in Q &\iff \sigma_j=b,\\
F^{-1}(c_\sigma)\in Q &\iff \sigma_j=b.
\end{aligned}
$$

**若恰有三块**，二分后必有两块同侧，另一块独占对侧。设独占者为 $P$，另两块为 $Q,R$。有 $|P|=|Q|+|R|$。把上节的界分别用于 $(P,Q)$ 和 $(P,R)$，便得到 $|Q|\le |R|$ 和 $|R|\le |Q|$。所以三块大小之比为 $2:1:1$。在上述至少一个时间方向，位 $j$ 取 $b$ 时恰好选中 $Q$，取相反值时恰好选中 $R$。见 [`weights`](Lean/ThirteenTrio.lean#L62)、[`branches`](Lean/ThirteenTrio.lean#L90)、[`one_direction`](Lean/ThirteenTrio.lean#L152)。

以上计数只保证至少一个时间方向。[补充推导](same-bit.md)把两次五步用一份中间实现接起来，对齐两列方向，再构造一种逐面相消的边权。[`Trio.both_directions`](Lean/ThirteenFork.lean#L78) 与 [`Trio.ten_motion`](Lean/ThirteenLeaves.lean#L82) 进一步证明，**去向与来向同时由同一个自由位决定**。若它属 $r$ 侧的 AD，十步后每次保向。若它属另一侧的 AD 或 BC，十步后每次翻向。控制位是 AD 时，十时刻整数环绕还要求每一行另有一个 BC 位翻动。

控制位是 BC 时，[交点补充](contacts.md)证明大块同一个自由分量上有两个不同的顶点，分别在小块中接到 $r$。每个交点在它对应的所有行中都读作 `BCDBC DBCDB`，再一步落在 C。把两个小块的面计数放回同一张图，共用的非零项只会异号相消，合计正贡献的面出现次数恰比负贡献多四次。见 [`Trio.two_roots`](Lean/ThirteenTwoRoots.lean#L93) 和 [`Panel.four_occurrences`](Lean/ThirteenTogether.lean#L79)。这里的四次按面表计数，不能与十二项中的四个剩余位置直接等同。

## 七　这次抽离了什么，又保留了什么

上一轮的问题容易诱使人把两次交点看成两个可独立收费的位置。合流时这样做没有根据。第一条推导保留跨边与第三点的关联，用整数势差把重复使用的部分消去。[十二项专篇](twelve-defect.md)解释了为什么这样反而能得到更强的界。

第二条推导把完整记录压缩成“哪些颜色有可能”和“哪些位置能沿固定底图相通”。压缩的代价是丢失联合分布。为了不把这种损失偷偷补成独立性，我们对每个传递命题都问同一件事，**换了一份见证后，所需前提还一定成立吗？** 对全体成立的前提能跨见证使用，只在某一份实现里成立的前提必须连着那份实现一起走。由此才得到一个可在两张相邻面上重复使用的顶点读数。

边权规则是本次找到的一种证书，尚无唯一性结论。寻找候选时用过局部时间记录试算、线性规划和稀疏化。正式证明直接给出四条关系规则，Lean 用定义代换、析取拆分与命题推理核对延续引理。具体说，第 2 行由交换两个时间槽得到，其余三行按端点展开为 $5\times6+4\times3+4\times2$ 个局部分支，其中包括相邻条件已经排除的组合。第三个顶点保持为命题变量。这里确有有限的局部逻辑分情况。验证不需要试算程序、求解器结论、地图枚举或不可避免构型表。[补充推导第四节](same-bit.md)另有一条使用 14 行关系的局部引理。若把“完全不分情况”也列为目标，两份证书仍有进一步简化的余地。

[局部引理源码](Lean/ThirteenFrame.lean)只导入 `Std`。图上的前提在 [Panel](Lean/ThirteenPanel.lean)、[Partner](Lean/ThirteenPartner.lean)、[Duet](Lean/ThirteenDuet.lean) 中逐条证明。[外圈与两块结论](Lean/ThirteenSealAll.lean)将这两层接起来。[研究首页](README.md)给出从干净目录复核的命令。可下载[交互页](two-halvings.html)单独打开，逐项检查外圈的 2、十二项界、等号的比例、同一三角面的三条十时刻记录和两端的六格相补条件。交互页只解释公式。证明以 Lean 文件为准。
