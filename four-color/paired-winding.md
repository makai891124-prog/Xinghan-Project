# 五个必经点排成两段以后，交点还能藏在哪里？

> **后续进展**　[第十三次推演](two-halvings.md)独立排除了[十二项双向非零](twelve-defect.md)，并在两块设定与有向三角面条件下去掉了长度限制。下文保留本轮当时的结论。

**星汉计划 · 观测与四色 · 第十二次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [上一轮的五个必经点](five-cuts.md) · [交互图](paired-winding.html) · [Lean 总入口](Lean/Study.lean) · [声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv)

> 沿交界圈走，五个点有循环次序。沿阻挡路走，它们又有线性次序。换一份起点以后，其中哪些点还能让根路径改道？

**本轮把共同选向推进到十项。** 在下述两块设定和三角面条件下，如果每个自由 BC 分量的对边表都不足十二项，就能推出五邻点双重复用。若没有双重复用，固定非 BC 位并同时处理这些短表后，仍有同一个至少十二项的分量，能在两个相反初值下分别承担奇数倍双绕数。见 [`ten_double`](Lean/TwelveFinish.lean#L91)、[`paired_long`](Lean/TwelveFinish.lean#L58)。

**任意长表上也有一条整数守恒律。** 固定非 BC 位，两份受阻起点只要在十步后各自翻动了这一位，它们的内项就相等，正负号也保留。内项非零、初值相反时，第一份记录的每条半程 BD 路都要遇到第二份记录的两个 AC 根区。至少一次相遇发生在选出的五点之外。若十步输出的非 BC 位也相同，两份记录有六个共同必经点。见 [`inner_rigid`](Lean/TwelveIntegral.lean#L117)、[`extra_crossings`](Lean/TwelveExtra.lean#L42)、[`six_common`](Lean/TwelveSix.lean#L78)。

**仍未证明一般长表总有一种安全初值，也未得到一般四色证明。** 本文给出这一步的路径判据和最短未决情形。

## 一、先分开三个“同一”

沿用[五邻点模型](Lean/ReturnMap.lean#L26)。删去中心 $v$，轮边界 $p,q,r,s,t$ 的相对颜色是 $A,B,A,C,D$。五邻点双重复用指能在删点图上找到一份合法着色，使五个邻点合计至多用三色，从而给中心留出一个颜色。

1. **同一张图。** 轮满足项目的平面条件，删点图有有限支撑。按 AD 和 BC 分组，固定指定点以后，所有合法实现合计至多给出两张分组图。使用同一张[有向三角面表](Lean/ReturnFlux.lean#L17)，内边的正反重数相消，仅余指定五圈。短表结论另用[邻点沿面连通](Lean/SharedLink.lean#L33)，即一个顶点的邻点分成两非空部分时，有经过该顶点的面跨越两部分。没有在这里从一般平面图推出这些附加条件。
2. **同一份记录。** $\sigma$ 给各自由分量选初值。做两轮五步换色检验，全部受阻记作 $\mathrm{live}(\sigma)$。十个时刻编号 $0,\ldots,9$，半程是时刻 5，末态另记作 $F(\sigma)$。经过顶点 $u$ 的每一条路和每一张面都读同一份 $u$ 的记录。$D_j(u)$ 表示它在时刻 $j$ 的相对色为 D。
3. **两份记录共用的量。** $\sigma,\tau$ 固定相同的非 BC 初值。它们的自由 BC 位可以有许多处不同。比较相反方向时只要求 $\sigma_i\ne\tau_i$。把 $\sigma$ 的第 $i$ 位单独翻动并重新开始，另记作 $\sigma^i$。它可能不同于 $\tau$，也可能不同于十步末态。

对自由 BC 分量 $i$，记 $L$ 为恰含一个 $i$ 内点的三角面给出的有向 AD 对边数，按重数计。交界圈的边在分量里面，对边在分量外面，二者长度不能混用。沿用[净量总和](Lean/CoherentPulse.lean#L36)、[保向则净量为零](Lean/CoherentCollar.lean#L32)、[整除性](Lean/SixParity.lean#L120)和[整数分解](Lean/TenBalance.lean#L55)。受阻时有

$$
\sum_i N_i=10,\qquad 10\mid N_i,\qquad N_i\ne 0\ \Longrightarrow\ F_i(\sigma)\ne\sigma_i .
$$

对十步翻向的位，$N=10(O+I)$。$O$ 是外部有向事件之和，$I$ 是含两个分量内点的面的内部整数项。绕数是 $N/5$，故“奇数倍双绕数”就是 $N=20k+10$，允许负值。任一受阻起点总有至少一位满足它。

## 二、为何两个内项连符号都相同

外点的 $D_0$ 与 $D_7$ 等价时称同侧，反之称异侧。分量内一条边两旁有这两类第三点时，称为交界边。这里的侧别由记录定义。沿交界边 $y\to z$，层级 $h$ 取 $0,\ldots,9$，局部修正整数 $d$ 满足 $10d+h(z)-h(y)=\pm1$。先看一条边，取

$$
\phi(k)=-[k>0]-[k>5],\qquad J(y,z)=2d-\bigl(\phi(h(z))-\phi(h(y))\bigr).
$$

方括号是真值的 0、1 编码。$J$ 在 $0\to1$ 和 $5\to6$ 上等于 $+1$，反向等于 $-1$，其他边为零。一个检验是 $9\to0$。它的 $d=1$，势差也是 2，所以 $J=0$。这把原先只看跨零位置的计数移到相隔五级的两处。见 [`two_jumps`](Lean/TwelveIntegral.lean#L28)。

为什么这两处特别？记 $M(u)=[D_3(u)\lor D_4(u)]$。在上述两类边上，$J=M(y)-M(z)$。半程分组给出 $M$，同一顶点在两份受阻记录中有相同的 $M$。进一步，在这条边和真实第三点形成的三角形上，对于异侧第三点，三点在时刻 4 的根命中情况、第三点的初值和三点的半程分组给出特殊跨越的识别条件。跨越一旦确定，又能恢复所有第三点的侧别。由此得到双向传递，另一份记录在同一条边上仍有这样的跨越，所有相邻第三点各自保持侧别。见 [`phase_signals`](Lean/TwelvePhase.lean#L15)、[`phase_face`](Lean/TwelveChange.lean#L60)、[`phase_transfer`](Lean/TwelveChange.lean#L87)。

只对某条挑出的圈求和还不够。Lean 对每张有向面的三个循环位置比较修正读数，用两项总和为零的面贡献消去非交界处，再按原重数相加。留下的分别是 $2I_\sigma$ 与 $2I_\tau$，逐项相等。故

$$
\boxed{I_\sigma=I_\tau}.
$$

这一步只要求两份记录受阻、本位各自十步翻向、初始非 BC 位相同。无需假设两份记录的交界圈完全相同，也没有假定它们末态相同。见 [`phase_loss`](Lean/TwelveIntegral.lean#L51)、[`loss_same`](Lean/TwelveIntegral.lean#L86)、[`inner_rigid`](Lean/TwelveIntegral.lean#L117)。

## 三、把循环次序和线性次序放回同一批点

设 $I_\sigma\ne0$，本位十步翻向。由[上一轮所用的非零圈](Lean/TenExact.lean)选出一条正积分简单交界圈。可以反向读圈，所以这里的正积分没有决定 $I_\sigma$ 的符号。旋转到第 0 层，沿圈读出整数高度

$$
H=h+10\sum_{\text{已经走过的边}}d .
$$

$H$ 每步只变一，绕完一圈至少增十。利用第一次越过某一高度前的最后两步，在同一条圈上依次取到连续的 $1\to2\to3$ 和 $7\to8\to9$。中间可以下降，其他位置也可以多次经过同一层。下文用层号称呼选中的点。见 [`positive_origin`](Lean/TwelveCyclic.lean#L81)、[`rising_chain`](Lean/TwelveCyclic.lean#L27)、[`cyclic_blocks`](Lean/TwelveCyclic.lean#L98)。

- 起点时，2 和 8 是所有 $q\to t$ 的 BD 路的必经点。3、7 各有 AC 路连到 $p$，1、9 各有 AC 路连到 $s$。见 [`start_arms`](Lean/TwelveRegionPin.lean#L37)。
- 时刻 5，在 $2\!-\!3,7\!-\!8,8\!-\!9$ 每条边的两侧，能分别取到接往 $s$ 和 $p$ 的第三点。拼接两条 AC 根路与中间任一端点得到一条 $p\to s$ 走法。平面分离迫使每条 $q\to t$ 的 BD 路遇到它。AC 与 BD 不能在同一份着色的同一点重合，于是中间端点必经。见[两侧第三点](Lean/ElevenMiddle.lean)和 [`both_blocks`](Lean/TwelveRegionBoth.lean#L44)。

对不同必经点 $a,b$，定义 $a\prec b$ 为能从 $q$ 沿半程 BD 路到达 $a$ 并避开 $b$。若从两端都能避开 $b$ 到达 $a$，就能拼出一条避开 $b$ 的全路，矛盾。由此得到严格全序。走法允许重复顶点，次序对应从 $q$ 出发的首次到达。若两必经点有边相连，中间夹着另一个必经点就能用该边绕过它。见 [`cut_compare`](Lean/TwelveOrder.lean#L64)、[`cut_asymm`](Lean/TwelveOrder.lean#L81)、[`cut_trans`](Lean/TwelveOrder.lean#L86)、[`cut_adjacent`](Lean/TwelveOrder.lean#L106)。

因此 **2、3 连为一段，7、8、9 连为另一段，8 在 7 与 9 之间**。连续性针对全体必经点的有序子列。证明允许两段交换、各自反向，尚未声称所有排列均能由实际平面图实现。见 [`cut_blocks`](Lean/TwelveOrderBlock.lean#L67)。

## 四、两份记录的路径在哪里相遇

再要求 $\tau$ 也受阻且本位十步翻向，初始非 BC 位相同，$\sigma_i\ne\tau_i$。由第二节，两份记录有同一个非零内项。先追踪同一条有向边的端点。

| $\sigma$ 中的层级 | $\tau$ 中的层级 | 两端点半程的 AC 根 | 读数 $J$ |
| --- | --- | --- | --- |
| $0\to1$ | $5\to6$ | 从 $s$ 换到 $p$ | 两边都是 $+1$ |
| $5\to6$ | $0\to1$ | 从 $p$ 换到 $s$ | 两边都是 $+1$ |

同一顶点初始的 B、C 对调，区分了两种跨越。半程根命中再把两者分开。见 [`phase_switch`](Lean/TwelveRoot.lean#L30)、[`reverse_switch`](Lean/TwelveRoot.lean#L74)。

取第一行的一个端点。把 $\tau$ 中从 $p$ 到它的 AC 路，接上它在 $\sigma$ 中回到 $s$ 的 AC 路。拼出的 $p\to s$ 路只使用图的邻接关系，沿路读了两份着色。任取 $\sigma$ 的一条半程 BD 路，必与这条拼接路相交。它不能遇到 $\sigma$ 自己的 AC 部分，只能遇到 $\tau$ 的 $p$ 根区。用第二行重复一次，得到与 $\tau$ 的 $s$ 根区的交点。

于是同一条 BD 路上有两个交点 $m,n$。它们在 $\sigma$ 中属于 BD，在 $\tau$ 中属于两个不同的 AC 根区。若相同或相邻，两根就会在 $\tau$ 中连通，与受阻矛盾。两点都在半程改变了颜色，且各自在两份半程分组中都属于自由分量。见 [`root_cross`](Lean/TwelveCross.lean#L65)、[`two_encounters`](Lean/TwelveCross.lean#L119)。这里是**每条路上存在两个交点**，交点可以随路而变。

### 交点能否正好就是那五个点？

把“稳定”定义成两份实现的半程颜色相等。沿 $0\to1$ 后端稳定，沿 $1\leftrightarrow2$ 两端稳定性等价。另一边，$5\to6$ 的后端稳定，$6\leftrightarrow7$ 与 $7\leftrightarrow8$ 都传递稳定性。最后一条需要用到十时刻记录与根命中，单从两色邻接看不出来。见 [`stable_01`](Lean/TwelveStable.lean#L77)、[`stable_12`](Lean/TwelveStable.lean#L96)、[`stable_56`](Lean/TwelveStable.lean#L67)、[`stable_67`](Lean/TwelveStable.lean#L87)、[`stable_78`](Lean/TwelveStable.lean#L106)。

沿整数高度归纳，每次回落都重新检查传播条件。可选择第三节的两段，使第 2、7、8、9 层的四个点同时稳定。第 9 层点的半程颜色由通往 $r$ 的同组路径固定。这样选出的 $7,8,9$ 在 $\tau$ 中只能读作 $2,3,4$。局部允许的另一种读数 $6,5,4$ 在这次选择中被排除。见 [`swap_seven_nine`](Lean/TwelveRegionSwap.lean#L79)、[`split_seven_nine`](Lean/TwelveRegionSplit.lean#L53)、[`first_rise`](Lean/TwelveFirst.lean#L22)、[`stable_rise`](Lean/TwelveRise.lean#L26)、[`ordered_stable`](Lean/TwelveOrdered.lean#L29)。

剩下第 3 层。它若在半程改色，只能接到 $\tau$ 的 $s$ 根。并且原来一侧的第三点判定改变，迫使至少一个非 BC 位在十步输出时不同。见 [`changed_three`](Lean/TwelveTwo.lean#L80)、[`stable_23_or_output`](Lean/TwelveTwo.lean#L88)。

故 $m$ 必在五点之外，$n$ 若位于五点之中，只能是第 3 层点，且要有非 BC 输出差异。见 [`extra_crossings`](Lean/TwelveExtra.lean#L42)。选定这五点以后，结论对 $\sigma$ 的所有半程 BD 路同时成立。

### 若输出的非 BC 位也相同

对第三点恢复第 7 时刻的读数，再恢复半程 AC 根。原来的 $7,8,9$ 在另一份记录中也都是必经点。交换两份记录，利用内项相等，再取对方的一组三点。两组在 $\sigma$ 中的层级分别为 $7,8,9$ 与 $2,3,4$，故六点不同。它们在两份半程 BD 路上都是必经点，各组三点各自连续，半程颜色逐点相同。见 [`trace_preserved`](Lean/TwelveRegionTrace.lean#L56)、[`common_789`](Lean/TwelveCommon.lean#L81)、[`common_triple`](Lean/TwelveSix.lean#L44)、[`six_common`](Lean/TwelveSix.lean#L78)。

六点都稳定，前面的两个交点必须在这六点以外。两组三点可以取自不同记录的交界圈。没有证明它们在同一条圈上，也没有从初值相同推出非 BC 输出相同。更不能用这八个**路上顶点**直接增加 $L$。下一节必须独立对**面上的对边**计数。

## 五、两个方向共用多少条对边

以下采用反设中必然成立的条件，**所有起点受阻**。若其中一个起点没有受阻，就有换色出口。仍取相同的非 BC 初值，相反的第 $i$ 位，且两份净量都非零。由保向则零，两份都十步翻向。记共同内项为 $I$。

### 同侧与其余对边分开计数

令 $A_*$ 表示在两份记录中均为同侧的对边出现次数。同侧判别沿一条 AD 边不变。证明得到两条互补的界

$$
8|I|\le A_*,\qquad 4|I|\le L-A_* .
$$

第一条来自[同侧行列式](Lean/ElevenLedger.lean)。它的有向和是 $2I$。若只在一份记录中同侧，可能产生非零行列式的那个标记会把端点沿初始 AD 分量连回 $r$。这样它的侧别在两份记录中都固定，产生矛盾。于是只需要两份共同同侧的边。将行列式乘四，减去顶点势差，每次出现最多承担一个单位。势差求和消去，得到第一条。见 [`common_H`](Lean/TwelveBound.lean#L27)、[`shared_inside`](Lean/TwelveBound.lean#L38)。

第二条把同一张三角面上的两份内部传递量相加。按初始 D 端定向。该端半程落在 AD 组时，非零传递量为 $\pm1$，相反初值强迫两份非零贡献符号相反。落在 BC 组时，传递量可为 0 或 2。若两份同时达到 2，第三点会出现一对特殊的 D 时刻记录。沿整个自由分量的同组边，这个条件逐点传递，直至与非零内项所需的第 2 层冲突。见 [`pass_allow`](Lean/TwelveSize.lean#L78)、[`flat_spread`](Lean/TwelveFlat.lean#L77)、[`pair_not_flat`](Lean/TwelveFlat.lean#L102)、[`pair_allow`](Lean/TwelveJointSize.lean#L28)。

这样，在共同同侧边上代价为零，在其他边上减去适当势差后，两份合计的绝对值不超过一。三角面求和给出 $2|I_\sigma+I_\tau|\le L-A_*$。这正是需要内项**同号且相等**的地方。两条相加得到 $12|I|\le L$。见 [`pair_bound`](Lean/TwelveBridge.lean#L52)、[`combined_cost`](Lean/TwelveJointSize.lean#L107)、[`inner_pair_twelve`](Lean/TwelveBound.lean#L82)。

### 两份外项也共用同一张表

令 $C_\sigma$ 按对边起点出现次数，计数同时被 $\sigma$ 与 $\sigma^i$ 的起始 AC 根命中的点。注意这里比较的是单翻起点。对 $\sigma,\tau$ 同一张面的两个有向贡献，各加上相应的整数势差，同时检查四种正负号组合。势差总和消去，入口在两端的计数合为 $2C_\sigma$。得到

$$
6|O_\sigma|+6|O_\tau|+2C_\sigma\le L,\qquad
8|I|+6|O_\sigma|+6|O_\tau|\le L .
$$

第一式用到 [`scales_jump`](Lean/TwelveOuterJoint.lean#L23) 和 [`outer_both_budget`](Lean/TwelveOuterDouble.lean#L79)。第二式利用共同同侧的边无法再提供外项，见 [`outer_joint_cost`](Lean/TwelveOuterFull.lean#L81)、[`combined_budget`](Lean/TwelveOuterFull.lean#L105)。若 $O_\sigma\ne0$，在邻点沿面连通条件下，[原入口与单翻后仍共用的根路径](Lean/TenBarrier.lean)给出 $C_\sigma\ge1$。两份外项都非零需要 $L\ge14$，见 [`outer_pair_fourteen`](Lean/TwelveOuterDouble.lean#L103)。

| 两份净量均非零时 | 必要条件 |
| --- | --- |
| $I=0$ | 两份外项均非零，故 $L\ge14$ |
| $I\ne0$ | $L\ge12\lvert I\rvert$，还要同时满足上面的联合界 |
| $L<12$ | 两个相反初值不可能都给出非零净量 |
| $12\le L<14$ | 两份外项均为 0，$I=\pm1$，两份净量同为 $+10$ 或同为 $-10$ |

最后两行见 [`pair_twelve`](Lean/TwelveBound.lean#L92) 和 [`short_joint`](Lean/TwelveOuterFull.lean#L114)。恰好十二项时还可由前两条计数界读出 $A_*=8$，余下四项。**这些都是必要条件，未构造出达到它们的真实图。**

## 六、一种方向如何同时保护所有短位

先固定非 BC 初值。对每个不足十二项的位，询问是否有任何一份允许的起点在该位取假且净量非零。若有就选真，否则选假。因为两个方向不能分别见证非零，选定方向便对所有其他自由 BC 位的取法都安全。故可一次固定全部短位。选择是经典存在性论证，没有给出高效算法。见 [`ten_direction`](Lean/TwelveBound.lean#L108)、[`ten_zero`](Lean/TwelveFinish.lean#L34)。

假设仍没有双重复用。每份起点必有一位承担奇数倍双绕数。短位已经全为零，因而该位只能来自长表。若每个长位各有一种初值避开所有奇数见证，同时选择这些初值就让总量 10 不可能成立。因此有同一长位、两份起点、相反初值，各自见证奇数倍双绕数。两份起点已经共同固定全部短位。见 [`paired_long`](Lean/TwelveFinish.lean#L58)。

对于这样一对见证，内项相等迫使奇偶分支同步。

- $I$ 偶时两份外项都奇，至少十四项。两份记录各自都要与自己的单翻起点满足[成对阻挡路条件](Lean/TenBarrier.lean)。
- $I$ 奇时，两个方向互换后，第三、四节的全部路径要求都成立。这时即使 $L$ 很大，仍须通过同一批顶点上的交叉检验。

[`paired_paths`](Lean/TwelveResult.lean#L54) 形式化了这组必要条件。[`nonzero_paths`](Lean/TwelveResult.lean#L72) 将路径的析取推广至两份净量均非零。若能在一个长位的所有相反初值对上排除这两类路径组合，[`protected_direction`](Lean/TwelveResult.lean#L92) 即给出对其余长位任意选择都安全的一种初值。对每个剩余长位做到这一步，[`paths_double`](Lean/TwelveResult.lean#L107) 就推出双重复用。

## 七、尚缺的一步

最短未决情形中，两份记录必须把八个共同同侧出现位置和四个其余出现位置用满。现在还不知道，两个不同 AC 根区迫使出现的交点，能否通过多个三角面共用一个顶点而不损失这四处的计数。一般长表还可以有更多余量。一个可检验的问题是，能否从交点向相邻面追踪，证明至少一处严格小于局部上界，或者为这种追踪构造一个满足全部起点约束的反例。只证明一次严格不等还只能处理取等情形。

这也说明为什么要先分开度量。沿圈量的是有向整数，沿路量的是强制先后，沿面量的是带重数的出现次数。只有证明它们通过同一个顶点或同一张面传递，才能把一种读数拿来约束另一种。

## 复核与边界

本轮新增 40 个 Lean 模块、139 条定理和辅助引理。项目累计 2420 条。见[复核方法](README.md#怎样复核)。探索时对局部时间记录做过有限试算，帮助寻找势函数和检验猜想。正式证明不读取这些结果，没有枚举平面图构型或导入外部可约性证书。Lean 使用归纳、局部分情况、`grind`、`omega` 和 `decide` 等。本文的“不依赖计算机辅助分类”按此范围理解。重放检查形式推导，不能替代对模型适用范围的判断。

[研究首页](README.md) · [第十一次推演](five-cuts.md) · [年末对谈](../reflections/2026/README.md) · [署名与许可](../LICENSE-DOCS.md)
