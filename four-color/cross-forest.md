# 四组双色路怎样用完同一张图上的边

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [推演总览](two-halvings.md) · [前篇 · 十五步出口](fifteen.md) · [最初的十二项](twelve-defect.md) · [Lean 入口](Lean/Study.lean) · [声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv)

**如果一条受阻的 BD 路要改道，下一份实现究竟能借用原图上哪些边？** 我们先固定一行，再换到另一行。第一步可以把空间余量算到零。第二步可以指明新路必须经过哪一侧，还能在两份实现之间构造外邻点的配对。

| 范围 | 本文结论 |
| --- | --- |
| 平面性采用项目的禁子式定义，另有三角形积分条件 | $n\ge3$ 个支撑点的任意二分，跨组边至多 $2n-4$ 条 |
| 固定平面五圈，删中心图有三角形生成闭走的证书 | 支撑表不含轮心时，AD／BC 的跨组边至多 $2n-5$ 条 |
| 同边界实现中一块恰占一半，无双重复用，另有边界环和条件 | 该块每份实现都恰有 $2n-5$ 条跨组边。AB、DC、AC、BD 四层都没有双色圈 |
| 在上述大块内任意翻一个自由 BC 分量 | 两侧连向 A 的边数之差等于两侧点数之差。连向 D 也一样。与另一个自由 AD 分量间的边有整数容斥等式 |
| 两份实现只交换一条边两端的 B、C | 三套真实配对。把两根临时连起来还有第四套。若原 B 端的外邻点同时接到两个 AC 根区，第四套恰有一对必须分开走向两根 |

这里的边按原图的两端点计数。先前[对边表](exact-slots.md)与[接触面表](star-flux.md)都按出现次数计数。没有额外的无重复条件时，不能把这些表长当作这里的边数。

## 一　怎样从平面性得到二分边数界

令 $G$ 是一张无自环、无重边的有限支撑图，$h$ 是任意真假标记。保留 $h$ 不同的端点之间的边。下文的 $m$ 是保留的无向边数，Lean 中的 [`mass`](Lean/ThirteenCrossMass.lean#L21) 用度数和 $2m$，归纳过程中始终在整数上运算。

平面性在项目中表示所有子式都没有 $K_5$ 或 $K_{3,3}$。另用 [`triangular`](Lean/ThirteenCrossFlat.lean#L21) 表示下列条件。对任意反对称整数边权，若每个三角形上的有向和为零，就存在顶点势使该边权等于终点势减起点势。[三角形生成闭走](Lean/ThirteenBasis.lean#L38)足以给出它，见 [`input`](Lean/ThirteenCrossFlat.lean#L101)。这个条件要独立给出。

**定理。** 在上述条件下，$m\le 2n-4$。证明见 [`cross_bound`](Lean/ThirteenCrossBound.lean#L74)。不需要先选平面嵌入，也不要求事先列出一张完整的面表。

### 共同邻点多时先分开

设 $xy$ 是同组边，$a,b,c$ 是三个不同的异组公共邻点。至少有一个三角形，例如 $xya$，满足删去它的三个点以后，$b,c$ 之间没有路。

反设三次都能避开，取三条分别绕开第三点的路，每条还避开 $x,y$。即使反复经过端点，也能截取只在两端碰到这五点的一段。把其余顶点称为外部。

- 若一个外部连通块同时邻接 $a,b,c$，将块内连接三处的路收成一个点。这个点与 $x,y$ 一起向 $a,b,c$ 提供九条边，得 $K_{3,3}$。见 [`keep_tree`](Lean/ThirteenCrossHub.lean#L24)、[`common_hub`](Lean/ThirteenCrossHub.lean#L40)。
- 否则每个外部块至多邻接三点中的两个。因此分别用于 $ab,bc,ac$ 的路的内部不会重叠。逐条收缩，三点之间得到三条边，连同 $x,y$ 得 $K_5$。见 [`narrow`](Lean/ThirteenCrossRoom.lean#L52)、[`three_paths_forbidden`](Lean/ThirteenCrossThree.lean#L18)。

这一步里，三条路可以取自不同的存在见证。把它们拿到同一张图上以后，交叠本身就给出第一种收缩。无需事先要求三路互不相交。

### 用同一个不等式处理缩边和切开

对 $n$ 作强归纳。三个点中至少有两个同组，所以至多有两条跨组边，见 [`three_budget`](Lean/ThirteenCrossMass.lean#L27)。若已无同组边，图中没有三角形。于是每一个反对称权都能积分。这样的图不能含圈，例如在圈上一条边赋一个净单位，就与势差矛盾。Lean 用另一种计数证明同一上界。此性质在缩边时保留，且每条边都没有共同邻点，故每缩一次恰好减一条边，最终 $m\le n-1$。见 [`triangular.forest`](Lean/ThirteenCrossTree.lean#L61)、[`acyclic.edge_bound`](Lean/ThirteenCrossTree.lean#L35)。

若有同组边 $xy$，令 $k$ 为其异组公共邻点数。

1. $k\le2$ 时将 $x$ 收到 $y$。损失恰为 $k$ 条跨组边，见 [`mass_shrink`](Lean/ThirteenCrossMass.lean#L43)。在缩后的图上先把三角形闭合的边权拉回，原边 $xy$ 上权值为零，故势差可降到新图。见 [`triangular.shrink`](Lean/ThirteenCrossFlat.lean#L66)。由归纳得 $m\le 2(n-1)-4+k\le 2n-4$。
2. $k\ge3$ 时用上面的分隔三角形切开。两张子图都更小，都含分隔三角形。把另一侧的内部收映到三角形中任一点，就可把待积边权拉回原图，故两张子图仍有积分条件。见 [`triangular.restrict`](Lean/ThirteenCrossFlat.lean#L77)。对两边同时用容斥。重叠部分恰好是三个顶点、两条跨组边，所以

$$
n_1+n_2=n+3,\qquad m_1+m_2=m+2,
$$

$$
m\le (2n_1-4)+(2n_2-4)-2=2n-4.
$$

两次容斥分别见 [`count_parts`](Lean/ThirteenCrossParts.lean#L38)、[`mass_parts`](Lean/ThirteenCrossParts.lean#L96)，切开后的归纳见 [`cut_score`](Lean/ThirteenCrossCut.lean#L58)、[`too_many`](Lean/ThirteenCrossBound.lean#L24)。

## 二　为什么是五个根名额

回到删中心的固定平面五圈。用 $p,q,r,s,t$ 表示固定座位，依次读到 $A,B,A,C,D$。每份实现按 AD 和 BC 二分。支撑表无重复，大小为 $n$，先假定它不含轮心。把轮心补回去，赋给它 BC 标记。新添三条跨组边，分别通向 $p,r,t$。对需要积分的权，删点图上的势 $\psi$ 已经给定，每一席 $i$ 都要求轮心势为

$$
\psi(x_i)-W(v,x_i).
$$

由相邻两条辐条所在的三角形，上式五个值相等。于是整图也满足积分条件。见 [`tr_center`](Lean/ThirteenCrossCenter.lean#L33)。上界为 $m+3\le2(n+1)-4$，即

$$
m\le 2n-5.
$$

见 [`five_upper`](Lean/ThirteenCrossFive.lean#L23)、[`border_upper`](Lean/ThirteenCrossFive.lean#L61)。这一步没有要求只有三块。

反过来，假设没有五邻点双重复用，且完整的同边界实现表中某一分组 $P$ 恰占一半。用前文的边界环和条件 `RimLaw`，由大块的[接根性质](Lean/ThirteenStarAnchor.lean#L38)可知每份实现的每个跨组双色连通分量都碰到五圈。这个性质也排除了孤立的轮心出现在支撑表中，见 [`off_center`](Lean/ThirteenCrossUnique.lean#L79)。在每份实现中采用以下根。

| 双色层 | 保留的根 | 五圈上其他相应点怎样接入 |
| --- | --- | --- |
| AB | $q$ | $p,r$ 直接接 $q$ |
| DC | $s$ | $t$ 直接接 $s$ |
| AC | $p,s$ | $r$ 直接接 $s$ |
| BD | $q$ | $t$ 经这份实现的 BD 阻挡路接 $q$ |

见 [`link_roots`](Lean/ThirteenCrossRoots.lean#L54)。同一层内若有 $n_i$ 个顶点、$r_i$ 个根，至少有 $n_i-r_i$ 条边。从根开始，在尚未覆盖的路上取第一条走向新顶点的边。每次只增加一个顶点，至少增加一条以前没有算过的边。见 [`path_first`](Lean/ThirteenCrossGrow.lean#L19)、[`grow_score`](Lean/ThirteenCrossGrow.lean#L30)、[`rooted_lower`](Lean/ThirteenCrossGrow.lean#L66)。

每个顶点恰在两层，每条跨组边恰在一层，见 [`palette.double_count`](Lean/ThirteenCrossLayers.lean#L78)、[`palette.partition`](Lean/ThirteenCrossLayers.lean#L84)。故

$$
m\ge (n_{AB}-1)+(n_{DC}-1)+(n_{AC}-2)+(n_{BD}-1)=2n-5.
$$

**上界与下界相等，四层必须分别取等。** 任意删去一条跨组边，就无法让四层仍各自接到这五份根。若该边有同一对颜色的替代路，就能把所有根路径每次使用这条边的地方都换掉，产生矛盾。见 [`replace_edge`](Lean/ThirteenCrossUnique.lean#L38)、[`exact_budget`](Lean/ThirteenCrossUnique.lean#L61)、[`layer_equalities`](Lean/ThirteenCrossEqual.lean#L34)。

主推导入口为 [`half_forest`](Lean/ThirteenCrossPanel.lean#L62)。在三块反设中，由[十五步出口](fifteen.md)得到的大块恰占一半，故 [`three_forests`](Lean/ThirteenCrossPanel.lean#L80) 将这里的逐行取等与此前的十步回返、BC 控制位和三块轮换放在一起。本节未要求邻点沿三角面连通。

## 三　单翻守恒与两次容斥

任选自由 BC 分量 $J$，在某一初始实现中，令 $J_B,J_C$ 是它的两侧。记 $e(X,Y)$ 为一端在 $X$、另一端在 $Y$ 的边数。用颜色名表示相应颜色在全图的点集。AB 层取等给出

$$
e(B,A)+1=|B|+|A|.
$$

只翻 $J$，其余自由位全部保持。把两行相减，分量外的项逐个抵消。对 BD 层同样做一次。

$$
e(J_B,A)-e(J_C,A)=|J_B|-|J_C|=e(J_B,D)-e(J_C,D).
$$

这是 [`bit_balance`](Lean/ThirteenCrossBalance.lean#L62)。例如 $J$ 只含一条边的两个端点，则两端的 A 邻点数相等，D 邻点数也相等。没有假定两侧本来等大。边数怎样从双计数恢复见 [`layer_double`](Lean/ThirteenCrossAmount.lean#L41)、[`fits.amount`](Lean/ThirteenCrossAmount.lean#L58)、[`balance_of_rows`](Lean/ThirteenCrossTrade.lean#L47)。

现在再选一个自由 AD 分量 $I$，其两侧记为 $I_A,I_D$。在只翻 $I$ 的实现中再写一遍上式。四份实现按 $+,-,-,+$ 合并，留下

$$
e(J_B,I_A)+e(J_C,I_D)=e(J_C,I_A)+e(J_B,I_D).
$$

特别地，$J$ 和 $I$ 之间的边数为偶数，不能只有一条。见 [`balance.mixed`](Lean/ThirteenCrossTrade.lean#L87)、[`mixed_zero`](Lean/ThirteenCrossMixed.lean#L81)、[`even_contacts`](Lean/ThirteenCrossMixed.lean#L92)。四份实现来自两个独立的自由位，不要求时间轨道依次访问它们。逐行受阻来自无双重复用的反设。

**换路的落点。** 若初始 B 点 $u\in J_B$ 有两个不同的同色邻点 $a,b$，共同色 $L$ 为 A 或 D，则只翻 $J$ 以后，$a,b$ 仍在同一 BL 层中相通。任取支持这条路的顶点集合，它都必须包含一个原来的 $J_C$ 点。否则这条路可原封不动搬回初始实现，还避开了 $u$。原来的 $a,u,b$ 就有了同色替代路。见 [`noBypass.fork`](Lean/ThirteenCrossFork.lean#L41)、[`force_meet`](Lean/ThirteenCrossMeet.lean#L31)、[`fork_through`](Lean/ThirteenCrossGate.lean#L42)。这里允许分量有许多入口。

## 四　一条控制边，两端邻点怎样配对

令 $u,z$ 相邻。初始实现 $\sigma$ 在这里读 B、C，另一份实现 $\tau$ 只把它们交换。此处不需要接触面数取等。下文的“外部”指同时去掉 $u,z$，与“在自由分量外”在这次单边交换中一致。

在 AB 层里，先看 $\sigma$，删去 $u$。每个外部 AB 连通分量都与 $u$ 的一个 A 邻点相接。存在性来自从 $u$ 出发的路，截掉最后一次离开 $u$ 以前的部分即可。唯一性来自该层没有圈。同理看 $\tau$，删去 $z$。两份实现留下的外部完全相同。于是同一个外部连通分量给两端各指定一个 A 邻点。这就是配对。见 [`last_leg`](Lean/ThirteenCrossPorts.lean#L32)、[`unique_port`](Lean/ThirteenCrossPorts.lean#L52)、[`match_rows`](Lean/ThirteenCrossMatch.lean#L53)。

| 要配的外邻点 | 用来配对的路 | 结论 |
| --- | --- | --- |
| A | AB | 原图中双向唯一 |
| D | BD | 原图中双向唯一 |
| D | DC | 原图中双向唯一 |
| A | AC | 加一条辅助边后双向唯一，在原图至多有一个例外 |

前三套见 [`three_matchings`](Lean/ThirteenCrossPairs.lean#L42)。同一套配对中的公共邻点只能与自己配，长度零的路已满足条件。不同配对的外部连通分量不能重叠，见 [`pairs.fixed`](Lean/ThirteenCrossPorts.lean#L69)、[`pairs.disjoint`](Lean/ThirteenCrossPorts.lean#L74)。这两句话限定在同一套配对中。

### 第四套为什么需要另看

AC 有两个根 $p,s$。在删中心图中把 $p,s$ 临时相连，称辅助图为 $G^+$。四层现在都只需一个根，合计至少 $2n-4$ 条跨组边，恰好等于原数目加一。故每层仍无替代路。$u,z$ 都不在五圈上，新边不会制造它们的邻点。第四套配对由 [`joined_forest`](Lean/ThirteenCrossJoined.lean#L45)、[`no_extra_spoke`](Lean/ThirteenCrossJoined.lean#L72)、[`last_matching`](Lean/ThirteenCrossFourth.lean#L46) 得到。

一条辅助图的路即使多次来回经过新边，仍可化为一条原图路，或化为两段分别连接两根的原图路。只需沿路归纳，下一步若走了辅助边，就根据此前最后到达的是哪个根来保留或消去一次穿越。见 [`tie_segment`](Lean/ThirteenCrossBreak.lean#L25)。若没有外部原图路，则任何支持这条辅助路的顶点集都同时含两根。两对若都必须借用辅助边，就会共享同一个外部连通分量，故两对其实相同。见 [`tie_necessary`](Lean/ThirteenCrossBreak.lean#L47)、[`pairs.single_break`](Lean/ThirteenCrossBreak.lean#L61)。

如果 B 端在初始行确实同时碰到两个 AC 根区，结论还能加强。具体沿用 [pivot](Lean/ThirteenStarCut.lean#L78) 的条件，它包括两个固定的 A 邻点分别接到 $p,s$。若它们都能在原图外部接到自己的配对点，再各走一步都能接到读 C 的 $z$，两根就相通了。这与同一行的 BD 阻挡路冲突。因此

**恰有一对不同的 A 邻点只能分接两根。其余配对全部保留在原图。**

见 [`split_real`](Lean/ThirteenCrossSingle.lean#L54)、[`split_exact`](Lean/ThirteenCrossSingle.lean#L80)。论证使用真实的坐标对应和边的存在性。唯一性指配到哪个顶点，并没有要求所有允许折返的行走记录都相同。

## 五　还没有推出的事

以上单翻结论适用于任意长度的自由 BC 分量。四套逐点配对要求只交换两个相邻点。最后的“恰有一对”还使用了两根同时接触的前提。不能因为存在一对交点，就断言整条长分量等价于两个点。[下一篇](strip-order.md)证明两列外邻点分别共用首尾时，四套配对必定逐位同步，并给出第一帧与第七帧的传递定理。

这里的边数与分离论证使用禁子式、路径归纳、容斥和整数恒等式，无需平面图分类表或求解器。前篇十五步出口的发现和局部命题拆分见[方法说明](fifteen.md)。一般四色证明尚未完成。可在 `four-color/Lean` 运行 `python -B verify.py --replay` 复核。
