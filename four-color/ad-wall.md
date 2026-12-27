# 同一层 BC 分量，怎样把五级读数拆成十个真实顶点

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [主文](two-halvings.md) · [十二项](twelve-defect.md) · [同位分支](same-bit.md) · [BC 位的十四面下界](fan-contradiction.md) · [Lean 总入口](Lean/Study.lean)

> 先把某个点的读数抽离出来。再沿每一张相邻面要求它还是那个点，沿两轮换色要求它还是那一行。这个要求能测到多少空间结构？

取大块 $P$，控制两轮去向和来向的自由分量 $j$ 属于 AD。**有另一个自由 BC 分量 $k$ 把 $j$ 与五圈隔开。它至少有十个不同的顶点，且有一条经过至少十点的简单圈。** 两个小块都对同一张有向边表给出总量二。把这张表任意拆成简单圈，每个小块都得在其中找到正量圈。允许两个小块选中不同的圈。

这给出了一个必要条件。[十二项的四个余位](exact-slots.md)计的是带重数的对边。这一次的十计的是另一个分量里的**不同顶点**。在 [BC 控制分支](fan-contradiction.md)中计的十四又是面出现次数。三个数字不能直接相加。

## 一　条件和结论

沿用固定平面五圈、有限支撑，删去原中心后固定边界 $p,q,r,s,t$ 为 $A,B,A,C,D$，并固定支撑外取色。按每个顶点属于 AD 还是 BC 的整幅图样分块。反设没有双重复用，恰有三块。以下用一张定向三角面表，其内部边成对抵消，剩下规定五圈。还用到闭走可由三角形生成的条件 $\mathrm{TriangleSpan}$，使沿每个三角形和为零的反对称整数边权能写成顶点势差。

由[同位结论](same-bit.md)，大小为 $2:1:1$。在 AD 分支，分别对每个小块做一次下图的读数。这里写出 $Q$，对 $R$ 要把 $b,d$ 各自取反。

$$
P_{j=b}\ \xrightarrow{\ 5\ }\ Q\ \xrightarrow{\ 5\ }\ P_{j=d},
\qquad b=d\ \Longleftrightarrow\ j\text{ 在 }r\text{ 侧}.
$$

按 $Q$ 的输入 $\eta$ 编号，两头有实际行 $\iota\eta,\kappa\eta$，各自一一填满指定半块。两头在 $k$ 上的值可以不同。见 [`AdRun`](Lean/ThirteenAdRun.lean#L42)、[`ad_legs`](Lean/ThirteenAdRun.lean#L58)、[`injections`](Lean/ThirteenAdSync.lean#L46)。这里的 $r$ 侧指从 $r$ 只经 AD 点和自由 BC 点能到达的一侧。

- 若已经给出两批这样的实际运行，[`joint_wall`](Lean/ThirteenAdJoint.lean#L69) 不要求邻点沿面连通。
- 加上邻点沿面连通，[`three_tracked`](Lean/ThirteenAdResult.lean#L65) 把两类控制位放回同一个三块命题。[`small_double`](Lean/ThirteenAdResult.lean#L87) 给出充分条件。对三块中的每个候选控制位，若 BC 型的接触面都少于十四次，AD 型的每个分隔性自由 BC 分量都少于十点，就有双重复用。具体量词见 [`smallControls`](Lean/ThirteenAdResult.lean#L74)。
- 尚未排除满足这些下界的三块情形。一般块数仍然开放。这些命题也保留了面表与闭走生成等输入。

## 二　为什么所有非零交界都用到同一个分量

固定一批，先用两种标记读同一个点。普通标记沿用 $P$ 的侧别，另一种把侧别翻转。两种标记都保留实际取色。要解释 $\kappa\eta$ 的前一帧，控制位上的两列必须按 $b=d$ 与否对齐。恰好在接触 $j$ 的面上用翻转标记，别处用普通标记。每个面各自的整数边权和为零，见 [`prev_read`](Lean/ThirteenAdMirror.lean#L103) 和 [`flat`](Lean/ThirteenAdFace.lean#L77)。

共边不能任意读两次。在同一条边上比较两侧的延续，差额只能由一条两端均为自由 BC 的边承担。若差额非零，一侧第三点在 $j$，另一侧第三点是固定 AD 点。把每次边出现与反向出现配对，允许同一边重复。总差额为二，正单位数恰好多出两个，见 [`pair_mobile`](Lean/ThirteenAdMatch.lean#L65)、[`bridge_either`](Lean/ThirteenAdHinge.lean#L91)、[`excess`](Lean/ThirteenAdRead.lean#L69)。

取其中一处非零，边上的自由分量记为 $k$。给 $j$ 到 $k$ 的边记 $+1$，反向记 $-1$，其余记零。三角形必有两点同组，相邻同组点又在同一分量上，故这份边权在每个面上闭合。它有一个整数势。固定 AD 第三点沿同组路接到外圈，势与外圈相等。$j$ 处的势则相差一。避开 $k$ 的路全程不改变势，于是从 $j$ 到五圈的每条路都经过 $k$。见 [`exact_transfer`](Lean/ThirteenAdPotential.lean#L61)、[`separatesRim`](Lean/ThirteenAdWall.lean#L92)、[`wall`](Lean/ThirteenAdWall.lean#L96)。

再取任何一对这样相接的面。从 $j$ 的第三点经公共边任一端走到固定 AD 第三点，再接到外圈。两头及固定 AD 路都避开 $k$，中间那个端点就必须在 $k$。对另一个端点也如此。证明只依赖 $P$ 的空间关系，所以换成另一批 $R$ 也用同一个 $k$。见 [`bridge_common`](Lean/ThirteenAdCommon.lean#L71)。

## 三　把整批的时间限制用回同一张面

从循环写成 $(u,z,w)$ 的面取有向边 $u\to z$。两端都要在 $k$，第三点 $w$ 满足以下任一条件。

1. $w$ 在 $j$ 且在 $r$ 侧。
2. $w$ 是固定 AD 点且在 $r$ 的另一侧。

这使 $w$ 在本面所用的标记下总是外侧固定 AD，出发和返回的实际颜色也一样。保留每次出现组成 [`word`](Lean/ThirteenAdWord.lean#L45)。对任意势，沿表的势差和为零，见 [`word_balanced`](Lean/ThirteenAdZero.lean#L58)。

用大写 A、D 表示 $Q$ 中外侧固定的 A、D，B、C 表示固定的 B、C，小写 a、d 表示 $r$ 侧固定的 A、D，g、h 表示外侧与 $r$ 侧的自由 BC 点。按上面的取向，沿表读 $C\to A$ 与 $D\to g$ 各为 $+1$，反向为 $-1$，其他为零。记这份边值为 $W$。[`gradient_cut`](Lean/ThirteenAdMark.lean#L48) 与 [`word_sum`](Lean/ThirteenAdWord.lean#L116) 给出 $\sum W=2$。

**断点在 g。** 假设某个端点 $u$ 在 $Q$ 中读 g，另一端 $z$ 只能读 g、A、D。现在只取一行 $\eta$，在三个点上同步读取两段五步。相邻点的首末帧排斥与第三点约束给出下表。两端 $u,z$ 在 $P$ 里用不同的 B、C。

| $Q$ 中的 $z$ | 同一行的前提 | 在 $P$ 中两头的 $u$ |
|---|---|---|
| g 或 D | $Q_\eta(u)=C$ | 出发为 B，返回也为 B |
| A | $Q_\eta(u)=B$ | 出发为 C，返回也为 C |

例如第一行，$u$ 在中间读 C 时，$z$ 读 B 或 D。若出发或返回的 $u$ 也读 C，另一个端点必须读 B。把这两项放回各自的五步，第三点前后同色就与边上的时间限制冲突。完整的单行蕴含见 [`Turn.oppose`](Lean/ThirteenAdSolo.lean#L37)，同一实际输入的提取见 [`turn`](Lean/ThirteenAdTurn.lean#L77)、[`word_latch`](Lean/ThirteenAdLatch.lean#L86)。

表里前提在 $Q$ 中占一半。结论中的每个等式在相应的 $P$ 半块中也正好占一半，因为还能单独翻 $k$。由有限集合上的包含和等重，三个事件完全重合。于是 $Q$ 的某一自由 BC 位与 $P$ 两头的 $k$ 同步，见 [`Halves.pull`](Lean/ThirteenAdHalves.lean#L50)、[`bit_iff`](Lean/ThirteenAdHalves.lean#L70)、[`sync_gate`](Lean/ThirteenAdSync.lean#L71)。

现在按这个共同事件限制输入。两头各自只多固定 $k$，其余点的可取色集合保持原样。需要恢复某一点时，修改整行的 $k$ 再用半块满射取回一行即可。无须假定一次恢复所有点，见 [`fixed_off`](Lean/ThirteenAdFreeze.lean#L67)。

这时删去 $k$，凡仍能接到五圈的点用普通标记，其余点用翻转标记。$j$ 必用翻转标记，固定 AD 点必用普通标记。相邻两点若都还需要传递侧别，就都在 $k$ 外，故标记一致。固定后的 $k$ 点已经不能同时读 B、C，无须再跨该点传递侧别。这样得到一份全图统一的边权，所有三角面上的和都是零，五边界上却仍为二。矛盾。见 [`far_read`](Lean/ThirteenAdFar.lean#L67)、[`link`](Lean/ThirteenAdSheet.lean#L62)、[`prev`](Lean/ThirteenAdSheet.lean#L76)、[`impossible`](Lean/ThirteenAdNoGate.lean#L61)。所以表中**任何一端均不能读 g**，见 [`no_gate`](Lean/ThirteenAdNoGate.lean#L80)。

## 四　五级为何必须展开为十级

把有向表拆成简单圈，取其中一个 $W$ 总量为正的圈。若经过 $Q$ 的自由 AD 点，沿全圈都会保持自由 AD，所有 $W$ 都为零。因此可以在这个圈上用下表。

| $Q$ 读数 | A | D | B、a、h | d | C |
|---|---:|---:|---:|---:|---:|
| $F$ | 0 | 1 | 2 | 3 | 4 |

从同一个第三点的两段限制得到 [`OnArc.neighbors`](Lean/ThirteenAdFive.lean#L30)，故每边

$$
5W(u,z)+F(z)-F(u)=\pm1.
$$

另一方面，在 $P$ 取一份固定的原始行，以 $M(u)$ 记该点是否为 B，取值零或一。$k$ 内每边的 $M$ 交替。于是给**每个真实顶点**赋同一个十级数

$$
H(u)=F(u)+5\big((F(u)-M(u))\bmod 2\big).
$$

它模五还原 $F$，模二还原 $M$。走正一步就是 $H$ 模十加一，负一步就是减一。各步的整数和在闭圈上等于 $5\sum W$，也是十的倍数。正圈至少要走十步。

更强地，令 $C_i$ 只数 $i\to i+1$ 的次数减反向次数，级别模十。对任意 $i$ 都有

$$
2 C_i = \sum W.
$$

[`LiftFive.across`](Lean/ThirteenAdCutTen.lean#L32) 证明单边读数恰好取所需的三个值，[`cut_law`](Lean/ThirteenAdCutTen.lean#L26) 证明总和公式。比如从四到五和从九到零都只能是 C 到 A，起点在原始行里的 B、C 恰好相反。从一到二和从六到七都只能是 D 到 B。见 [`address`](Lean/ThirteenAdAddress.lean#L78)。

最后使用 [`EndBalance.decompose`](Lean/ThirteenAdCycles.lean#L53) 的简单圈分解。圈的出发顶点表无重复，所以至少十个点真实不同。见 [`LongTurn`](Lean/ThirteenAdCircle.lean#L49)、[`hot_circle`](Lean/ThirteenAdCircle.lean#L80)、[`wall_size`](Lean/ThirteenAdJoint.lean#L77)。整张表每道切口的净次数为一。某一条正圈可以有更大净次数，由其他圈抵消，不能擅自把整张表压成一个只走十步的圈。

## 五　下一处约束

在每张所选三角形上，第三点的实际色前后一致。公共边另一侧的第三点未必满足这个条件。现在已经能在两种初始极性下都找到 A 到 D 的过渡。若另一侧有一个只能在 $Q$ 中读自由 BC 的第三点，能否再次锁定一个自由位，并确定这次回返是同向还是反向？[内侧计数与四相回返](inner-turn.md)给出了答案。反读内表，每种极性各有一个净单位，非零项的第三点共用一个自由位，两头在 $k$ 上反向。

验证入口为 [Study.lean](Lean/Study.lean)，声明与依赖可在[定理索引](checks/proofs.tsv)和[公理表](checks/axioms.tsv)中核对。证明使用有限色名的逻辑分支、布尔代数与整数算术，未调用平面地图分类表。复核命令见[研究首页](README.md)。
