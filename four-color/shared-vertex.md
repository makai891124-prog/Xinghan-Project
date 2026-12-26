# 四个起点，同一个顶点

[续篇 · 六条对边，根路径能从哪里进来？](six-edges.md)　在本轮的两块和有向三角面设定下，下一轮已把 −25 的排除推广到任意长度，并在邻点沿面连通时处理了六项表的单翻出口。

**星汉计划 · 观测与四色 · 第八次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [上一轮的负二环](coherent-loop.md) · [单点时刻实验](shared-vertex.html) · [定理索引](checks/proofs.tsv) · [公理审计](checks/axioms.tsv)

> 一张图上相邻的两个三角面用到同一个顶点时，即便它们分别属于不同分量的对边结构，也只能读取这个顶点在当前实现中的同一份记录。把这个条件同时施加到四个起点上，能否排除交叉积 $-25$？

**上轮四边表临界情形的负二环已经排除。一般四色证明仍未完成。** 这一轮的结果可以从两个方向读。

| 可以使用的条件 | 推出的结论 |
|---|---|
| 保留原有两块设定与有向三角面证书，假设所有起点都走满十步 | 只要一方的对边表不足六条，交叉积就不可能是 $-25$。因此若真的读到这样的 $-25$，整张表中必有一份起点能提前退出。见 [`short_no_minus25`](Lean/SharedLimit.lean#L63)、[`short_wins`](Lean/SharedLimit.lean#L75)。 |
| 同样的设定与面表，再要求每个顶点的邻点能沿三角面相连 | 对**单独一份**走满十步的记录，每张不足六条的对边表的净量为零。若全是短表，任意起点都有出口，推出双重复用。见 [`short_zero`](Lean/SharedLimit.lean#L49)、[`short_exit`](Lean/SharedLimit.lean#L103)、[`short_double`](Lean/SharedLimit.lean#L113)。 |

两条结论都允许任意多个自由 BC 分量，也允许负自环。边数计入重数。若假设没有双重复用，则任何产生 $-25$ 的两个分量，**各自**都需要至少六条对边，且长度为偶数，见 [`long_pair`](Lean/SharedLimit.lean#L119)。尚未证明六条足够产生这种交叉积。

最初我们得到过一个看似能持续回返的数字方格。让同一顶点在不同面上保持身份以后，这个方格失去了几何实现的可能。想先看矛盾发生在哪里，可以直接读第四节，或在[单点时刻实验](shared-vertex.html)的第 04 节切换时刻 5、4、3、2。

## 一、空间的环、起点的方格与时间的读数

沿用 [Setup](Lean/ReturnMap.lean#L26) 的五圈、删点图、有限支撑、合法起始着色、$A\,B\,A\,C\,D$ 边界与两块假设。固定第一位投影，B、C 在一侧，A、D 在另一侧。用到环流时还要给定[有向三角面抵消证书](Lean/ReturnFlux.lean#L17)。这张表要求每个三角形的边都真实相邻，内部有向边按重数反向配平，外部留下指定五圈。它单独没有规定顶点周围的面如何相接。这里的 [双重复用](Lean/Reduction.lean#L277) 容许重新选择整份删点着色，目标是让五个邻点中出现两次颜色复用。

1. **空间中的环。** 对初始自由 BC 分量 $i$，取相关三角面上正对它的有向 AD 边，保留方向与重数。若可以重排成 $(a,b),(b,d),(d,e),(e,a)$，就称它有四边表。表一经选定，各份初态共用。
2. **起点中的方格。** $s^i$ 表示仅翻动起点 $s$ 的第 $i$ 个开关。四角为 $s,s^i,s^{ij},s^j$。每角都从头检验十步。其余开关的初始值相同。
3. **时间中的读数。** 顶点 $u$ 在起点 $s$ 的相对角色记为 $g_s(u,t)$，时刻为 $0,\ldots,9$。第十步另用实际末态。$U_s(u)$ 表示读到 D 的时刻集。同一份初态中所有面片都使用这个函数，跨初态允许改变。时刻 2 的根命中指完成两次操作后，第三次交换使用的 AC 根分量是否包含该顶点。

走满两轮受阻检验的起点称为 `live`。原始净量记作 $N_i(s)$，除以五得到净绕数。上一轮证明了对每份 `live` 起点有

$$
N_i(s)\in5\mathbb Z,\qquad \sum_{i\in I}N_i(s)=10,\qquad
F_i(s)=s_i\Longrightarrow N_i(s)=0,
$$

其中 $I$ 是自由 BC 分量表，$F$ 是十步后按原始分量读取的输出。四边表还满足 $N_i\in\{-5,0,5\}$。如果某份起点提前退出，就可得到双重复用。共同保向与总量十在 `live` 条件下矛盾，所以寻找共同保向点是反证路线的一部分。

交叉积为

$$
D_{ij}(s)=\bigl(N_j(s^i)-N_j(s)\bigr)
          \bigl(N_i(s^j)-N_i(s)\bigr).
$$

上轮的有向交替方格必有 $D_{ij}(s)=-25$。单独一个负乘积并不自动保证四次异步更新都合法。第五节解释为什么反设会同时迫使乘积等式和这四次更新，以及它为什么导致矛盾。

## 二、一次真正的局部排除

### 共同第三点排除了哪些时刻？

在一条 AD 边的两端，分别记 D 时刻集为 $U,V$。设这条边正对一个会翻向的 BC 分量，且 $0\in U,7\in V$。我们证明

$$
\boxed{2\in V\Longrightarrow3\in U,\qquad
       5\in U\Longrightarrow4\in V.}
$$

只看两个端点的稀疏和邻接条件，推不出这两条蕴含。必须把同一三角面的第三个顶点 $y$ 放回来。

用 $Z$ 表示 $y$ 的 D 时刻集。它从 B 回到 C 时，$8\in Z$。它从 C 回到 B 时，$9\in Z$。它的十个时刻存在首尾接缝，我们只在真正连续的窗口内使用先后规则。窗口内一个 D 后面两步依次是 B、C。若端点在连续三个时刻都没有 D，那么第三刻读到 A。相邻的 $y$ 不能同时读到 A，所以要在这个窗口里补上一个 D。

若任一蕴含失败，则两端给出共同的空窗。$U$ 在 1 至 3 和 6 至 8 都没有 D，$V$ 在 4 至 6 没有 D，且第二个端点在时刻 1 为 A。

* 若 $y$ 从 B 回到 C，时刻 1 为 C，时刻 8 为 D。前述空窗和稀疏性依次迫使它在 2 和 5 都取 D。这会与 $2\in V$ 或 $5\in U$ 中触发检验的那一项冲突。
* 若 $y$ 从 C 回到 B，邻接迫使它在 1 取 D。时刻 9 为 D，6 至 8 的窗口遂迫使 6 为 D。这样 2 至 5 都不能再放 D。第一条蕴含失败时 $V$ 的 3 至 5 需要补点，第二条失败时 $U$ 的 2 至 4 需要补点，均矛盾。

这段证明使用的是同一个 $Z$。若为不同边各造一份 $y$ 的记录，两个窗口的限制就会脱开。见 [`open_time`](Lean/SharedTape.lean#L35)、[`seam_ends`](Lean/SharedTape.lean#L88)、[`open_gate`](Lean/SharedTape.lean#L117)、[`shared_gate`](Lean/SharedTape.lean#L167)。

### 四条边共用邻点时，净量恒零

在四边表中，时刻 0 和 7 的 D 都沿相邻两端交替。若这两个时刻标在不同的对角线上，将上面的蕴含用于四条边。如果一对相对顶点的记录相等，环和反向抵消。若两对都不同，连续三时刻窗口把四个中心限制在同一窄区间，边权变成中心之差，沿环相加仍为零。见 [`opposite_zero`](Lean/SharedOpposite.lean#L208)、[`ring_seven`](Lean/SharedRing.lean#L59)。

因此，若 $N_i\ne0$，可以循环移动起角，使 $a,d$ 在 0、7 都读到 D。两者的时刻集只能一份为 $\{0,3,7\}$，另一份为 $\{0,4,7\}$。同时 $b,e$ 在时刻 4 都属于 AC，**恰有一个**被该步的根分量命中。见 [`same_side_split`](Lean/SharedClock.lean#L216)、[`ring_divided`](Lean/SharedRing.lean#L94)。

现在假设四角还有一个共同邻点 $y$。在时刻 3，$a,d$ 一端为 D，另一端为 A 且未被命中。邻点 $y$ 只能是 B 或 C。若为 B，下一时刻变成 C。若为 C，它与未命中的 A 相连，也未被命中，下一时刻变成 A。两种情况下 $y$ 都在时刻 4 属于 AC，于是 $b-y-e$ 将两端连入同一 AC 分量。它们的命中状态必须一致，矛盾。

故对有这种公共邻点的分量，所有 `live` 起点都满足 $N_i=0$。只要 $s,s^i,s^j$ 三份相关起点均受阻，就有

$$
\boxed{D_{ij}(s)=0.}
$$

见 [`no_shared_hub`](Lean/SharedHub.lean#L164)、[`capped_zero`](Lean/SharedRing.lean#L139)、[`capped_cross`](Lean/SharedRing.lean#L152)。单顶点 BC 分量若有四边表，自动满足这个公共邻点条件，见 [`singleton_capped`](Lean/SharedRing.lean#L161)。若除了一个有四边表的分量之外，其余自由 BC 分量都有这样的公共邻点，整张表最多承担一个正单位，故每份起点都能退出，见 [`capped_exit`](Lean/SharedRing.lean#L174)。

### 允许更大的面片

把没有初始自由 BC 归属的三角面拼起来。给定若干正向、反向的分量对边表，若和面片拼接后按重数相消，只剩边界 $L$，则两份记录的有向净量差之和恰好等于

$$
\sum_{(u,v)\in L}\bigl(w_s(u,v)-w_t(u,v)\bigr).
$$

若边界时刻集不变，或权差来自同一个顶点势，则右侧为零。若只圈住 $i$ 并比较 $s,s^j$，一个交叉因子已为零。若取 $i$ 的正向表和 $j$ 的反向表，比较有向方格的第一步 $s\to s^i$，右侧必须等于 $10$。因而这样的面片若有零边界变化就排除了该次传递。见 [`patch_change`](Lean/SharedPatch.lean#L80)、[`patch_stamp`](Lean/SharedPatch.lean#L90)、[`patch_potential`](Lean/SharedPatch.lean#L164)、[`no_patch_cross`](Lean/SharedFlow.lean#L53)、[`patch_jump`](Lean/SharedFlow.lean#L63)。

这里需要真实的面片拼接证书。任意挑选的分量集合不一定能由所需的边界围住。

## 三、一张三角面表，为什么能强迫一条对角路径？

把四边表的四角放到时刻 5。若该表净量非零，第二节已将 $a,d$ 定在 BC 一侧，且一个是 B、另一个是 C。$b,e$ 都在 AD 一侧。后两个点不可能在同一 AD 分量中。

原因是每次换色后，我们也在重设四个角色的名字。时刻 4 的 AC 顶点集，恰好等于时刻 5 的 AD 顶点集。边没有变，时刻 4 的根分量就能在这个 AD 子图中完整找回来。若 $b,e$ 在那里连通，就不能只命中其中一个。见 [`last_change_side`](Lean/SharedHit.lean#L46)、[`last_support`](Lean/SharedHit.lean#L72)、[`follow_hit`](Lean/SharedBridge.lean#L28)、[`split_masks`](Lean/SharedBridge.lean#L43)。

接下来只用空间邻接。把初始分量 $i$ 和它的全部直接邻点记为 $H_i$。在它的诱导子图中，按时刻 5 的两组分量给顶点做标记。令 $p(u)$ 表示 $u$ 与 $a$ 同分量，$q(u)$ 表示 $u$ 与 $b$ 同分量。两者均取 0、1。用这两个指示量定义有向边权

$$
W(u,v)=p(u)q(v)-q(u)p(v).
$$

任一接触 $i$ 的三角面的三点都在 $H_i$。两组分三个点，总有两点同组。它们彼此相邻，两个指示量都相同。于是三条边的 $W$ 之和为零。

**这个零为什么也落到指定分量的对边表上？** 只保留至少一端在 $i$ 内的边权。所有保留下来的边都在面表内部，按正反方向消去。逐面看，有两个或三个顶点属于 $i$ 的面仍贡献零，完全不碰 $i$ 的面也贡献零。恰有一个顶点在 $i$ 内的面留下的是对边权的负值。所以对边权之和为零。这个论证容许重边和重访，不必先在图外画一个想象中的圆盘。见 [`flat_near`](Lean/SharedFlat.lean#L24)、[`flat_collar`](Lean/SharedFlat.lean#L92)。

若两条对角线各自都不连通，就只有有向边 $(a,b)$ 贡献 $+1$，环和不可能为零。既然 $b,e$ 已经断开，便得到

$$
\boxed{a\ \text{与}\ d\ \text{在时刻 5 的 BC 子图中沿}\ H_i\ \text{连通。}}
$$

见 [`hex_flat`](Lean/SharedHex.lean#L35)、[`hex_ring`](Lean/SharedHex.lean#L56)、[`hex_local`](Lean/SharedLocal.lean#L45)、[`local_bridge`](Lean/SharedDisk.lean#L51)。路径经过哪些点可以随初态改变。下一步需要的是对每份初态，它在那一份记录里同时满足所有时刻的限制。

## 四、把同一条路往回读三步

这一节额外假设 [ConnectedLinks](Lean/SharedLink.lean#L33)。固定一个顶点 $z$，把它的邻点任意分成两个非空集合，总有一个以 $z$ 为顶点的三角面，其余两角分别属于两边。若邻点按面依次排成一圈或一条链，就能从一边走到另一边时找到这样的面。这里把它写为单独条件，不能只凭有向边配平就擅自使用。

假设一份走满十步的记录在四边表上给出非零净量。选好起角，让 $a$ 记录为 037，$d$ 记录为 047，数字串只写 D 出现的时刻。

| 时刻 | $a$ | $d$ | 这一刻的约束 |
|---|---|---|---|
| 5 | C | B | 第三节证明它们在 $H_i$ 内由一条 BC 路连接。 |
| 4 | B | D | 另一对角 $b,e$ 都在 AC，且恰有一个被命中。 |
| 3 | D | A | $d$ 未被命中，四角全在根分量外。 |
| 2 | C | C | $a$ 被命中，$d$ 未被命中，两者在 AC 中必须断开。 |

**为什么时刻 3 的根分量进不了整个 $H_i$？** 点 $a$ 取 D。点 $d$ 取 A，下一刻变 D，说明它这次没有被命中。若它的任一邻点被命中，就会沿这一条边把它也连入 AC 根分量。因此 $b,e$ 都不在根分量中。见 [`third_corners`](Lean/SharedLink.lean#L77)。

沿实际的根路径从五圈向内走。若一个分量外的顶点 $z$ 同时邻接 $i$ 中的点和 $i$ 外的点，邻点连通条件就给出一个跨过这道分界的三角面。它在 $i$ 的对边表上留下以 $z$ 为端点的边，故 $z$ 必须是四角之一。根本身已有五圈上的外邻点，走到下一点时前驱又提供一个外邻点。逐步应用这个理由，路径上每一点连同所有邻点都留在 $i$ 外。见 [`link_corner`](Lean/SharedLink.lean#L59)、[`third_outside`](Lean/SharedLink.lean#L124)、[`no_entry`](Lean/SharedLink.lean#L152)、[`no_entry_neighbor`](Lean/SharedLink.lean#L158)。

**为什么时刻 5 的整条路都能退回时刻 2？** 对路径上的每个顶点，时刻 5 为 B 或 C，故时刻 4 为 B 或 D。时刻 3 没有被命中，所以它当时为 D 或 A。这又迫使时刻 2 为 A 或 C。空间中的每条边依旧存在。这条路完整地成了时刻 2 的 AC 路，见 [`pull_two`](Lean/SharedDisk.lean#L32)、[`follow_two`](Lean/SharedDisk.lean#L64)。

可是在时刻 2，$a,d$ 都是 C，只有 $a$ 的下一刻变成 D。它们不可能处在同一个 AC 分量。矛盾。

若不加邻点连通，仍得到必要条件 [`must_enter`](Lean/SharedDisk.lean#L79)。任何非零四边表都要求时刻 3 的根分量进入 $H_i$。有了邻点连通，该要求被排除，于是 [`disk_zero`](Lean/SharedDisk.lean#L100) 给出 $N_i(s)=0$。比较 $s,s^j$ 两份这样的记录，[`disk_cross`](Lean/SharedDisk.lean#L111) 给出 $D_{ij}(s)=0$。**只要一边是四边表，另一边可以任意长。** 交换两边的角色时，只需比较 $s,s^i$。

## 五、如果只知道有向边相消，还能走多远？

回到原来的面表条件。本节不要求邻点沿面连通。先从一份非零四边记录出发。定义

* $\chi_u(s)$ 为时刻 5 的 $u$ 是否读到 C，等价于时刻 3 是否读到 D。
* $h_u(s)$ 为时刻 4 的根分量是否命中 $u$。

两个量均用整数 0、1 表示。若对角 $a,d$ 的记录分别为 037、047，沿 $a,b,d$ 的两边权和为 $5h_b-3$。另一条路经过 $e$，相减后常数项消去。交换 037、047 会反向，两者相同则为零。见 [`middle_span`](Lean/SharedLinear.lean#L37)、[`linear_split`](Lean/SharedLinear.lean#L55)、[`linear_ring`](Lean/SharedLinear.lean#L87)、[`mid_three`](Lean/SharedGauge.lean#L43)。于是只要这条对角线在时刻 0、7 同时读 D，且两端在时刻 5 同属 BC，就有

$$
N_i(s)=5\bigl(\chi_a(s)-\chi_d(s)\bigr)\bigl(h_b(s)-h_e(s)\bigr).
$$

这里还不能把公式随意抄到另一个起点。我们需要两次固定。

### 固定时刻 4 的命中，也固定时刻 0、7 的对角

走满两轮的初态都从同一块出发，五步受阻必换块。既然最多只有两张允许的第一位读数，那么所有这些起点的时刻 5 都有同一张第一位读数。时刻 4 的根分量因此完全相同。第二轮末次交换的根分量也一样。见 [`half_mask`](Lean/SharedHit.lean#L35)、[`half_hit`](Lean/SharedHit.lean#L86)、[`last_hit`](Lean/SharedHit.lean#L95)。

现在假设起点表上**每一行**都走满两轮。若 $a$ 所在的初始 AD 分量有自由位 $k$，十步输出的单射性保证存在另一行，同时反转第 $k$ 位输入和输出。一个直观计数是，输入取相反值的行占半表，输出与原行相同的行也占半表，后者还包含原行，容不下前者。见 [`out_inj`](Lean/SharedOnto.lean#L37)、[`both_reverse`](Lean/SharedPin.lean#L30)。

在这另一行，时刻 0 和 7 的 D 都移到了 $b,e$。两点在 3、4 仍不能读 D，因为它们在时刻 5 同属 AD。它们在 2、5 也不能读 D，因为分别距离 0、7 太近。于是两点在时刻 4 **都**被命中，与原行恰有一个命中冲突。见 [`reverse_seven`](Lean/SharedPin.lean#L60)、[`corner_hit`](Lean/SharedHub.lean#L147)、[`opposite_hit`](Lean/SharedPin.lean#L78)。

这就排除了自由位 $k$。由 [`full_pin`](Lean/SharedPin.lean#L99)、[`locked_seven`](Lean/SharedGauge.lean#L99)，整张表共用同一条初始 D 对角线。连到边界的具体位置还能由 [`rim_link`](Lean/SharedRim.lean#L82) 读出。

### 连通性把一列差分的步长从五提高到十

第三节已经证明 $a,d$ 在时刻 5 同属一个 BC 分量。换起点时，第一位不变，两者的第二位只能一起翻或一起不翻。于是 $\chi_a-\chi_d$ 只能保号或变号，而 $h_b-h_e$ 固定。若一列有一个非零值，整列就只能在 $5,-5$ 中取值。若没有，整列都是零。见 [`mid_parity`](Lean/SharedParity.lean#L42)、[`pinned_parity`](Lean/SharedParity.lean#L101)、[`square_persistent`](Lean/SharedExclusion.lean#L30)。

所以任意两行都满足

$$
10\mid N_i(t)-N_i(s).
$$

只要 $i,j$ 之一有四边表，交叉积就含有这样一个因子，因此绝不等于 $-25$。见 [`ten_gap`](Lean/SharedExclusion.lean#L46)、[`no_minus25`](Lean/SharedExclusion.lean#L53)。若实际读到了 $-25$，反过来便知道整张表中必有出口，见 [`minus25_exit`](Lean/SharedExclusion.lean#L64)。这一推理不保证出口恰好位于给定的四个角。

### 原来那个不断重复的负二环去了哪里？

我们保留了先前走过的一段反证。额外假定正好四个自由 BC 分量、都有四边表、在整张表上没有即时回翻的负自环，且假设没有双重复用。每行总量十，每列最多贡献五，因此每行至少两个活跃位。无负自环又使每列至多一半的行活跃。四列恰好取等，遂有

$$
N_i(s)\in\{0,5\},\qquad N_i(s)+N_i(s^i)=5.
$$

这已经和上面的十整除冲突。更早的推导从同一反设还读出了以下结构。

1. 取一份 $N_i=5$ 的记录定向，使中间颜色为 $a$ 取 C、$d$ 取 B。若初始对角可以自由翻转，冻结到另一面就会使整片归零，和取等条件冲突。因此所有行满足 $N_i=5(\chi_a-\chi_d)$。见 [`tight_bad`](Lean/SharedJoint.lean#L41)、[`hold_zero`](Lean/SharedGauge.lean#L85)、[`cannot_hide`](Lean/SharedPort.lean#L64)、[`diagonal_law`](Lean/SharedPort.lean#L122)。
2. 若中间的两端都固定，则这一列恒定。若都自由，则可以同时翻动两端，得到 $-5$。这里用到没有双重复用才保证中间块的任意实现都有原像。仅知道初始块全受阻时，能推出的是 [`half_image`](Lean/SharedOnto.lean#L75)。见 [`half_onto`](Lean/SharedOnto.lean#L91)、[`half_swap`](Lean/SharedOnto.lean#L114)、[`one_middle`](Lean/SharedPort.lean#L139)。这样就要求**恰有一端自由**，可第三节的路径要求两端同属一个分量。此处已得到另一条独立矛盾，见 [`no_tight`](Lean/SharedBridge.lean#L70)、[`four_exit`](Lean/SharedBridge.lean#L80)。
3. 暂且只追踪恰有一端自由这一推论。每列都能由一个固定顶点读取。单翻一个中间自由分量，总量十不动，故有另一列反向变化。两列读取同一分量，互补关系就推广到全部起点。剩下两列也互补。见 [`single_reader`](Lean/SharedPort.lean#L197)、[`middle_trade`](Lean/SharedBalance.lean#L61)、[`middle_complement`](Lean/SharedBalance.lean#L118)、[`fixed_pairs`](Lean/SharedPairs.lean#L57)。
4. 对固定的一对 $i,j$，始终有 $N_i+N_j=5$。翻任一位，两列互换，所以 $D_{ij}=-(N_i-N_j)^2=-25$。同一对在每一个起点都能做四次合法的交替更新，两个方向都使同一个顶点在时刻 2 的命中状态取反，两个方向一起翻则恢复。见 [`hit_reads`](Lean/SharedFlow.lean#L131)、[`hit_parity`](Lean/SharedFlow.lean#L141)、[`pair_loop`](Lean/SharedFlow.lean#L161)、[`persistent_pairs`](Lean/SharedJoint.lean#L80)。只要求一个非空受阻闭集时，还有范围较小的 [`shared_faces`](Lean/SharedSigns.lean#L333)。

[交互页](shared-vertex.html)保留了这条推论。它让我们看到只留下两个方向符号和整数配额，为什么看起来可以一直回返。前面的路径证明说明这组要求无法在相应的完整假设下一同实现。由交替模式得到的其他充分条件也保留在 [`one_exception`](Lean/SharedJoint.lean#L94)、[`patch_exit`](Lean/SharedJoint.lean#L105)、[`junction_exit`](Lean/SharedJoint.lean#L147)、[`early_exit`](Lean/SharedJoint.lean#L174)、[`same_two_exit`](Lean/SharedJoint.lean#L187) 中。

## 六、哪些分量还能承担那两个绕数单位？

把对边表按初始 A 到 D、D 到 A 两个方向分开，将后者逐边倒写。任意顶点势的边差沿完整对边表相加为零。依次选取单个顶点的指示函数作为势，就得到两份 A 到 D 的表，**起点多重集相同，终点多重集也相同**。见 [`collar_gradient`](Lean/SharedPatch.lean#L112)、[`collar_margins`](Lean/SharedLength.lean#L104)、[`collar_even`](Lean/SharedLength.lean#L121)。

总长不足六，两份表就各自至多两项。若配对相同，原有向边反向抵消。若不同，两个起点交换了终点，恰好给出一个四步闭走。这个论证也处理重复顶点。见 [`short_pairing`](Lean/SharedShort.lean#L39)、[`short_form`](Lean/SharedLimit.lean#L31)。由此可以把第三至五节推广到所有短表。

在邻点连通条件下，每份走满十步的记录满足

$$
\boxed{\sum_{i:\,|L_i|\ge 6}N_i(s)=10,}
$$

其中 $L_i$ 是按重数保留的有向对边表。见 [`long_sum`](Lean/SharedLimit.lean#L84)。若没有这样的长表，空和为零，矛盾。于是每个起点都在前两轮内有出口，见 [`short_exit`](Lean/SharedLimit.lean#L103)、[`short_double`](Lean/SharedLimit.lean#L113)。若只看局部交叉积，一个短表和对应的两行受阻记录就给出零，见 [`short_cross`](Lean/SharedLimit.lean#L55)。

**下一处缺口。** 三对端点已经可以循环置换。此时一条长边表上可能有更多入口，第四节用到的四角全不命中尚未推广。一个具体问题是，若时刻 3 的根路径确实进入闭邻域，它需要经过哪些对边端点，能否用同一张表上时刻 2 与 5 的路径为各次进入配对？还需要处理更多第一位读数，以及一般平面图怎样归约到所需的面表和边界条件。

这也是这次关于观测的一点收获。我们可以先抽离长度，只留两个方向，再把两个方向编码成四种状态。真正限制编码的是重建时必须保留的对象。这里的对象是一条路。它的每一个顶点既参与邻面相消，又受同一条时间规则控制。先证明那条路存在，再沿它逐点往回读，才会碰到只看数字时看不出的矛盾。

---

本轮新增 30 个 Lean 模块、227 条定理及辅助引理，四色子项目累计 1,893 条。使用 Lean 4.37.1 与 Std。证明包含有限求和、路径归纳、短列表配对、角色讨论和整数算术，无需平面图构型分类表、交互页数据或外部求解器。[复核方法](README.md#怎样复核) · [总入口](Lean/Study.lean) · [短表结论](Lean/SharedLimit.lean)
