# 能否在同一份起点中消去所有八项表？

后续见[第十二次推演](paired-winding.md)。沿两种次序追踪同一批顶点，进一步把共同选向推进到十项。

**星汉计划 · 观测与四色 · 第十一次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [上轮的整数分解](integer-return.md) · [交互图](five-cuts.html) · [Lean 总入口](Lean/Study.lean) · [声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv)

> 如果同一个顶点必须为所有经过它的路径提供同一份十时刻记录，入口还能在另一份起点里换个位置，让原来的障碍反过来再出现吗？

**八项以内，我们可以同时消去。** 固定非 BC 位，允许所有自由 BC 分量任意选择初始方向。在起点及本位单翻起点都受阻的那些记录里，同一张至多八项的表，至多有一个初始方向可能给出非零净量。把每个短分量都设到避开这个方向的一边，所有短表便在同一份起点中归零，或已找到出口。若每张表都至多八项，就能推出五邻点双重复用。见 [`eight_direction`](Lean/ElevenDirection.lean#L36)、[`silence_zero`](Lean/ElevenDirection.lean#L89)、[`eight_exit`](Lean/ElevenDirection.lean#L107)、[`eight_double`](Lean/ElevenDirection.lean#L120)。

**一般内外同奇偶仍待证明。** 这次可以挑选起点，尚不能断言任意指定起点的八项净量都是零。对更长的表，十步翻向时的非零内项迫使第五时刻的每条 BD 阻挡路都经过同一批至少五个顶点。它们来自同一条交界圈。见 [`loop_cuts`](Lean/ElevenJoin.lean#L30)、[`inner_five`](Lean/ElevenJoin.lean#L49)。

## 一、把要比较的对象固定下来

沿用 [Setup](Lean/ReturnMap.lean#L26)。删去中心 $v$，在同一张有有限支撑的图上，五圈 $p,q,r,s,t$ 的相对初色依次为 $A,B,A,C,D$。轮的条件包含交错端点的路径相交性质。按 AD 和 BC 把颜色分成两组。固定指定点后，全部合法着色在这个投影下合计至多有两张分组图。再给定[有向三角面证书](Lean/ReturnFlux.lean#L17)，内边正反出现的重数相抵，仅余指定五圈。八项的整体结论还用到[邻点沿面连通](Lean/SharedLink.lean#L33)，即同一顶点的邻点被分成两个非空部分时，存在一张经过该点的面横跨这两部分。

这些是条件性定理的假设。这里没有从一般平面图推得全部条件。图上的路、面及换色共用一个顶点类型、一份邻接关系、一套固定点和同一张面表。

- $\sigma$ 给出每个自由分量的初始方向。$\sigma^i$ 仅将自由 BC 分量 $i$ 的方向翻转，再从头运行。称两轮五步检验都受阻为「受阻」。下文说某份起点对 $i$ **合格**，指它和它的单翻起点都受阻。
- $F_i(\sigma)$ 读十步末态的第 $i$ 位。十步后本位翻向是 $F_i(\sigma)\ne\sigma_i$。比较 $\sigma$ 和 $\sigma^i$ 的实验与此不同。
- $L_i$ 是恰含一个 $i$ 内点的三角面中，正对这个点的有向 AD 边表。记 $\ell_i=|L_i|$，按出现次数计数。表不要求是简单圈。$N_i$ 是表的净量，$N_i/5$ 是绕数。
- $D_j(u)$ 表示顶点 $u$ 在时刻 $j$ 的相对色为 D。外点 $D_0=D_7$ 时称同侧，反之称异侧。此判别沿 AD 边不变，见 [`align_iff`](Lean/ElevenLedger.lean#L26)。两类点的称呼由时间记录给出，不能预先把它们画成两个几何区域。

一份受阻起点满足 [总量为十](Lean/CoherentPulse.lean#L36)、[保向则为零](Lean/CoherentCollar.lean#L32)、[每项被十整除](Lean/SixParity.lean#L120)。因此必有一位翻向，净量形如 $20k+10$。对翻向位，[整数分解](Lean/TenBalance.lean#L55)给出

$$
N_i=10(O_i+I_i),\qquad 20\mid N_i\ \Longleftrightarrow\ O_i\equiv I_i\pmod 2.
$$

外项 $O_i$ 是异侧对边上入口事件的有向和。内项 $I_i$ 是两个顶点在分量内的三角面所留的整数，具体公式见[上轮第二节](integer-return.md)。本轮先把两个整数放回同一张表，再问非零事件在哪些初始方向上能够重复。

## 二、内部的一个整数单位，要用多少条外部对边？

记 $A_i$ 为同侧对边的出现次数。对每个 AD 外点 $u$，令 $X(u)$ 表示第五时刻属于 BC 组且第二步未被指定根命中，$H(u)$ 表示第五时刻属于 AD 组且第四步未命中。取值均为零或一。通过逐面相消可把内部整数写回同侧外边，见 [`both_fields`](Lean/ElevenLedger.lean#L36)、[`inner_on_collar`](Lean/ElevenLedger.lean#L50)。

$$
2I_i=\sum_{(a,b)\in L_i\ \text{同侧}}\bigl(X(a)H(b)-X(b)H(a)\bigr).
$$

给同侧初色 D 的点赋势 $1-2X$，同侧初色 A 的点赋势 $2H$，异侧点赋势零。将行列式乘四，减去终点势与起点势之差。沿同侧 D 到 A 的方向，结果为 $(2X(a)-1)(2H(b)-1)$，反向取负。每条只贡献一个符号。整张表上的势差之和为零，因此 $8|I_i|\le A_i$。见 [`det_sign`](Lean/ElevenLedger.lean#L77)、[`inside_bound`](Lean/ElevenLedger.lean#L89)、[`eight_inner`](Lean/ElevenLedger.lean#L108)。

若内项非零，还必须有异侧边。沿 AD 边同异侧一致，且每个顶点的入出次数相等，故异侧至少有两项。外项的六级势只需在异侧计数。对合格且十步翻向的分量，得到 [`mixed_gap`](Lean/ElevenEight.lean#L36)、[`mixed_six`](Lean/ElevenCost.lean#L78)、[`joint_budget`](Lean/ElevenCost.lean#L127)。

$$
I_i\ne0\Longrightarrow 8|I_i|+2\le\ell_i,\qquad
6|O_i|+A_i\le\ell_i,\qquad
\boxed{6|O_i|+8|I_i|\le\ell_i}.
$$

这就解释了为什么八项以内的混合表也只需研究外项。这里比较的是同一张表上两类边的次数，内部简单圈的顶点数没有被拿来当作表长。见 [`only_outer_eight`](Lean/ElevenEight.lean#L67)。两个整数都非零则至少十四项。

## 三、从两条根路径得到两个固定点

假设 $\ell_i\le8$，起点对 $i$ 合格且 $N_i\ne0$。由[六项归零](Lean/SixLimit.lean#L71)和表长为偶数，实际为八项。此时 $I_i=0$，$N_i=\pm10$。外项的事件写作

$$
E(d,b)=D_0(d)D_6(d)(1-D_3(d))D_3(b).
$$

旧根的 AC 路恰好命中两个 A 入口。$b$ 在单翻后丢失，$z$ 有一条在两份着色里都成立、避开 $i$ 的共同 AC 前缀。还存在两份里均在另一根一侧的入口 $w$。沿同一张图能接出

$$
z\longleftrightarrow y\longleftrightarrow b\longleftrightarrow u\longleftrightarrow w,\qquad y,u\in i,\quad y\ne u .
$$

旧色中 $y$ 为 C，$u$ 为 B，单翻后两者对调。用旧 AC 根路经 $u$ 接到另一根，任何旧 BD 阻挡路都要与它相交，交点只能是 $u$。在新实现里改用 $y$。因此**先有固定的 $u,y$，再任取阻挡路**。旧路都经过 $u$，新路都经过 $y$。入口、点和路径分别由 [`all_eight_pair`](Lean/ElevenEight.lean#L78)、[`two_hops`](Lean/ElevenRoad.lean#L132)、[`all_eight_pinch`](Lean/ElevenEight.lean#L108) 给出。若不存在双重复用，[`fixed_fork`](Lean/ElevenRoadFork.lean#L100) 还给出固定点两边的两条分支。

全异侧时还有更细的时间限制。[`shared_after_two`](Lean/ElevenRoadRead.lean#L119)、[`pinch_time`](Lean/ElevenRoadLate.lean#L92) 同时限制共同入口和相邻的 $y$。[`two_missed`](Lean/ElevenTight.lean#L129)、[`oct_147`](Lean/ElevenTightPorts.lean#L162)、[`oct_seventeen`](Lean/ElevenTightPorts.lean#L50)、[`seventeen_closed`](Lean/ElevenTightFace.lean#L330) 把两个旧未命中入口区分开来，其中 D 时刻集为 $\{1,7\}$ 的入口单翻后仍不命中。下面的整体论证允许混合表。

## 四、中心可以换人吗？

先看局部结果。若两端都非零，它们各要有一个 $E(d,b)=1$ 的事件。把两份记录放在一起，会迫使它们共用一个 D 顶点 $d$。沿此点周围的三角面传递会得到矛盾。见 [`same_center_impossible`](Lean/ElevenFanPair.lean#L130)、[`eight_next_zero`](Lean/ElevenProduct.lean#L25)、[`eight_product`](Lean/ElevenProduct.lean#L59)。

$$
N_i(\sigma)\, N_i(\sigma^i)=0.
$$

单有这条乘积式仍允许障碍从一个分量跑到另一个分量，再从另一份起点转回来。**要排除这种转移，只比较相邻的两份起点还不够。** 现在固定所有非 BC 位，任取两份对 $i$ 合格的记录 $\sigma,\tau$，允许其他 BC 位完全不同，并假设 $N_i(\sigma),N_i(\tau)$ 均非零。

### 第一步　找一个跨实现不变的读数

沿表给 AD 顶点标六级势。只用到其中第零级的判据，见 [`center_iff`](Lean/ElevenUnique.lean#L72)。

$$
h_6(d)=0\quad\Longleftrightarrow\quad D_0(d)=1\ \land\ d\text{ 在第五时刻属于 AD 组}.
$$

每个事件中心都在第零级。由于初始 AD 方向固定，两个起点在 $d$ 的初色相同。由于两块假设，所有受阻起点在第五时刻的分组图也相同。见 [`event_center`](Lean/ElevenUnique.lean#L87)、[`frozen_ad`](Lean/ElevenDirection.lean#L27)、[half_mask](Lean/SharedHit.lean)。所以 $\tau$ 的事件中心在 $\sigma$ 里仍在第零级。尚不能说它在 $\sigma$ 里也是异侧。

### 第二步　用另一份实现的邻接关系排除同侧

若 $\sigma$ 的表全异侧，六级势在净流方向上取等。第零级在出发点列中按重数恰出现一次，见 [`six_saturation`](Lean/ElevenTight.lean#L196)、[`oct_center_count`](Lean/ElevenUnique.lean#L30)。

对混合表，令 $C_0$ 只计异侧第零级出发点。把六级势在接近零级的两步压平，可以把 $d$ 的入边和出边单独计数，见 [`center_budget`](Lean/ElevenMixedCenter.lean#L73)、[`mixed_center_count`](Lean/ElevenMixedCenter.lean#L116)。

$$
4|O_i|+2C_0+A_i\le\ell_i.
$$

事件保证 $C_0\ge1$。同侧非空时 $A_i\ge2$，而 $6|O_i|+A_i\le8$。故 $A_i=2$，$C_0=1$。这两个同侧出现只能互相配对，同侧的一个端点只能有一个不同的对边邻点，见 [`small_side_mate`](Lean/ElevenSmallSide.lean#L27)。

反过来看 $\tau$ 中的丢失入口 $b'$。它一定有至少两个不同的对边邻点。否则所有贡献都在同一个入口与同一个中心之间往返，按方向抵消。更准确地说，有一条相邻边没有触发事件，见 [`event_has_blank`](Lean/ElevenMate.lean#L29)、[`event_mates`](Lean/ElevenMate.lean#L63)。**邻接表没有随实现改变。** 因而 $b'$ 在 $\sigma$ 里也有两个邻点，不可能是同侧。它的事件中心随之也在异侧，恰好落到唯一的异侧第零级点 $d$ 上。

### 第三步　沿同一个顶点的邻点传下去

在 $d$ 的分量内邻点上考察命题

$$
S_\sigma(y)=\bigl[\,\text{初色为 C}\ \Longleftrightarrow\ \text{第五时刻属于 BC 组}\,\bigr].
$$

事件所在的三角面给出一个使 $S_\sigma$ 成立的邻点。沿经过 $d$ 的相邻内点对，初色 B、C 相反，十时刻约束又迫使第五时刻的分组相反。于是 $S_\sigma$ 不变，见 [`event_marks_inside`](Lean/ElevenFanPair.lean#L84)、[`center_alternates`](Lean/ElevenFanPair.lean#L66)。由于 $d$ 在表中只出发一次，面方向守恒与邻点沿面连通使这个命题能传到所有相关内邻点，见 [`fan_partition`](Lean/ElevenRoadFan.lean#L100)。

特别地，它传到了 $\tau$ 的事件所在内邻点。对这个点，两份实现的第五时刻分组相同，$\tau$ 的事件也给出 $S_\tau$。于是两份实现的初色相同。这个点属于 $i$，所以 $\sigma_i=\tau_i$。这正是 [`center_agreement`](Lean/ElevenFanPair.lean#L98) 和 [`eight_direction`](Lean/ElevenDirection.lean#L36)。

## 五、把逐个分量的结论放到同一份起点里

固定非 BC 位为 $\rho$。对每个短位 $i$，问有没有一份对它合格、净量非零、且 $\sigma_i=0$ 的实现。若有就选 1，若无就选 0。若存在这样的见证，刚才的方向唯一性排除了所有取 1 的非零实现。若不存在，0 本身就安全。

每个问题都在同一个冻结范围内询问。选择时不需要先固定其余 BC 位。因此可以**一次选定全部短位**，随后任意改变长位。见 [`silence_fixed`](Lean/ElevenDirection.lean#L78)、[`silence_zero`](Lean/ElevenDirection.lean#L89)。这里用经典逻辑作存在性选择，没有宣称给出了高效寻找该方向的算法。

若所有表都至多八项，考察所选起点及其各个单翻邻居。若全受阻，每项都为零，和却必须为十，矛盾。因此该起点或其中一个单翻邻居有出口。由[出口推出双重复用](Lean/ReturnMap.lean)，五个邻点可以改用至多三色。见 [`eight_exit`](Lean/ElevenDirection.lean#L107)、[`eight_double`](Lean/ElevenDirection.lean#L120)。

这一段保留了两个区别。第一，八项结果给出可选的共同起点，六项旧结果对每一份合格起点成立。第二，净量归零并不推出十步后的方向必定复原。证明只用了保向推出零的方向。

## 六、十级圈怎样让一条阻挡路必须经过五个点？

这一段只需受阻起点、面证书和十步后本位翻向。假设 $I_i\ne0$。由[上轮的闭路定理](Lean/TenExact.lean#L85)，分量内部存在一条线积分非零的简单圈。每一条圈边 $yz$ 都有两类三角面的见证，第三点分别同侧和异侧。证书允许重复面，这里用的是存在这两类第三点。

用[十级表](integer-return.md)给内点赋层级 $h=0,\ldots,9$。层级来自十时刻记录，**层号和时刻是两种编号**。上轮证明每步满足 $\delta=10K_++h(z)-h(y)\in\{-1,1\}$。若闭路没有跨过某道普通交界 $k\leftrightarrow k+1$，取势 $\psi(y)=[h(y)>k]$。此时每一步都有 $K_+(y,z)=\psi(y)-\psi(z)$，整圈积分为零。故每道都跨过，见 [`level_cross`](Lean/ElevenMiddle.lean#L169)。

这轮用到了三道交界，分别是 $2\leftrightarrow3$、$7\leftrightarrow8$、$8\leftrightarrow9$。以其中任意一条见证边为例。

1. 两个端点的十时刻记录，加上一位同侧第三点的记录，迫使两个端点在第五时刻恰好一 B 一 D。再拿**同一对端点**去读另一侧的第三点。每个共用第三点在第五时刻被根 $p$ 命中，当且仅当它是异侧。见 [`forced_signals`](Lean/ElevenSignals.lean#L13)、[`forced_clock`](Lean/ElevenSignals.lean#L58)、[`record_key`](Lean/ElevenMiddle.lean#L107)。
2. 因此有一个同侧第三点 $a$ 经 AC 路连向 $s$，另一个异侧第三点 $b$ 经 AC 路连向 $p$。经 $y$ 拼出一条 $p$ 到 $s$ 的路，除 $y$ 外全是 AC 点。由平面交错，任意 $q$ 到 $t$ 的 BD 路只能在 $y$ 与它相遇。改用 $z$ 再拼一次，**同一条 BD 路还必须经过 $z$**。见 [`middle_pinch`](Lean/ElevenMiddle.lean#L72)、[`forced_middle`](Lean/ElevenMiddle.lean#L137)。受阻保证至少有一条这样的 BD 路，见 [`middle_bd`](Lean/ElevenMiddle.lean#L29)。
3. 三道交界覆盖五种不同层级。故在同一条交界圈上，可以先取五个互异的点，每一条第五时刻的 BD 路都经过它们。两道涉及第八层的边可能使用不同的第八层点。这里只证明至少五个，没有规定它们沿 BD 路的次序。见 [`loop_cuts`](Lean/ElevenJoin.lean#L30)、[`inner_five`](Lean/ElevenJoin.lean#L49)。

反过来，只要找到一条第五时刻 BD 路，绕开分量内某一指定层级的所有点，就有 $I_i=0$，见 [`middle_route_zero`](Lean/ElevenJoin.lean#L57)。[交互图](five-cuts.html)可以切换交界和拼接端点，观察同一条阻挡路要同时通过哪些点。

### 第三点还有哪些空间限制？

删去所有固定 BC 点。由 [`locked_bc_path`](Lean/ElevenSide.lean#L30)、[`rim_barrier`](Lean/ElevenSide.lean#L52)，固定点中有 $q$ 至 $s$ 的路，剩余部分的 $r$ 到不了 $t$。由 $r$ 出发可达的部分记为 $R$。若所有起点受阻，非零内项还迫使同侧对边上存在一个 $H=1$ 且经 AD 连向 $r$ 的点，整个 $i$ 位于 $R$。见 [`inner_root`](Lean/ElevenAnchor.lean#L54)、[`inner_region`](Lean/ElevenAnchor.lean#L75)。

也可以保留 BC 初色，同时把时间同侧性与所在区域不符的 AD 分量翻转，见 [`reset_bc`](Lean/ElevenSideRegion.lean#L49)、[`reset_eq`](Lean/ElevenSideRegion.lean#L56)、[`reset_coil`](Lean/ElevenSideReturn.lean#L116)。交界的第三点中，同侧一类和异侧一类各自都要出现至少两种不同的 $(D_4,D_1,p_4,p_5)$ 读数，其中 $p_j$ 表示该时刻的根命中。在这次整体翻转中，变色与保色两类也都要有这种差异。见 [`third_side_diverse`](Lean/ElevenSideTrace.lean#L113)、[`third_reset_diverse`](Lean/ElevenSideTrace.lean#L99)。这里是在整张交界子图上比较，并不要求一条边旁有四个第三点。

## 七、剩下的问题比逐行同奇偶小在哪里？

假设没有双重复用。此时所有起点都受阻。在任意固定的非 BC 背景下，把所有短位设到第五节选定的方向，称剩下的起点组成的集合为 $Q$。它允许所有长位任意变化。

对 $Q$ 内的每一份起点，全部短表归零，至少一张长度不小于十的表承担 $20k+10$。这张表的外项为奇数时，有[成对阻挡路的限制](Lean/TenBarrier.lean#L54)。内项为奇数时，则有前述五个必经点，而且整个分量都在 $R$。见 [`odd_everywhere`](Lean/ElevenGlobal.lean#L36)、[`reduced_odd`](Lean/ElevenResidual.lean#L31)。

再作一次逐位选择。对每个长位，如果它曾在 $Q$ 里以初值 0 承担上述奇数障碍，就选 1，否则选 0。这次选完仍有一位要承担奇数障碍。它不会取 0，否则它自己就是应当选 1 的见证。所以它现在取 1，又曾有一份取 0 的见证。由此得到 [`both_directions`](Lean/ElevenResidual.lean#L57)。

$$
\forall \rho\quad \exists i,\ \ell_i\ge10,\quad
\forall b\in\{0,1\}\quad\exists\sigma\in Q:
\quad \sigma_i=b,\qquad N_i(\sigma)\equiv10\pmod{20}.
$$

**两份见证共享冻结的非 BC 位和全部已选短位。其他长位可以不同。** 强行把它们当成相邻起点，会遗漏真正需要证明的部分。

每次在当前起点挑一个这样的长位，仅翻这个初始位，再从头观察。有限性迫使出现双向的一对相邻起点，或一条至少四个不同起点的简单有向圈。见 [`finite_travel_four`](Lean/ElevenCycle.lean#L55)、[`move_triangle`](Lean/ElevenResidual.lean#L108)、[`long_cycle`](Lean/ElevenResidual.lean#L126)。这个过程是选择奇数位单翻得到的关系，不能等同于反复应用十步回返映射 $F$。

**下一步可以只保护每个长位的一种初始方向。** [`sign_double`](Lean/ElevenResidual.lean#L84) 给出一个充分条件。在一组冻结背景里，为每个长位各选一侧，使该侧的所有相关合格起点都满足下列两条。

- 外部能找到一条旧 BD 路，其在 $i$ 内的点都被新 AC 根命中，或能找到一条新 BD 路，其在 $i$ 内的点都避开旧根命中。定义见 [roadEscape](Lean/TenBarrier.lean)。这会破坏外项非零所需的成对阻挡。
- 内部缺少五个必经层级中的至少一个，或 $i$ 有顶点在 $R$ 外。这里“缺少”是指该层没有一个顶点被所有第五时刻 BD 路共用。不同的候选点允许用不同的绕路排除。

两条一起给出双重复用。我们尚未证明每个长位都能选到这样的一侧。特别是，必经点可以串在同一条 BD 路上，单凭数量还得不到矛盾。下一处值得检验的是这些点在同一条路上的次序，与两类第三点沿交界圈的次序能否同时成立。

## 复核与边界

本轮新增 31 个 Lean 模块，151 条定理和辅助引理。见[复核方法](README.md#怎样复核)。探索中试算了有限的局部十时刻记录，用来寻找不变量。正式证明从图、面、时间窗口和方向假设推导，不读取搜索结果或平面图构型库。使用 Lean 的逻辑与算术自动化，包括 `grind`、`omega`、`decide` 和局部分类讨论。这里“不依赖计算机辅助分类”指没有依赖穷举平面图构型的可约性检验。

这份工作是对一个有明确附加假设的五邻点问题的推进。一般四色证明、每份受阻起点内外同奇偶、所有长位的单侧排除，都没有在这里完成。

[研究首页](README.md) · [第十次推演](integer-return.md) · [年末对谈](../reflections/2026/README.md) · [署名与许可](../LICENSE-DOCS.md)
