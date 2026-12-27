# 十二张接触面取等，整个控制分量还能有几个点？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [本轮主文](two-halvings.md) · [原十二项](twelve-defect.md) · [两条分支](same-bit.md) · [两处交点](contacts.md) · [Lean 入口](Lean/Study.lean) · [声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv)

**恰有两个点，且它们直接相邻。** 这个结论用到邻点沿三角面连通。只要求一张内边正反配对的面表时，已经能证明表中恰好出现两个控制点。它们分别在自己的整批十步过程中留下同一串记录 **BCDBCDBCDB**。每个点各有六次从 AD 邻点进入的有向边出现。

[六邻点与必经点](fan-order.md)继续处理取等的单边。下面先分清两张表。

| 数什么 | 假设 | 十二项时已经得到什么 |
|---|---|---|
| [对边](exact-slots.md) $L$。只数恰有一个点在目标分量的面，记下另两点之间的边 | 至多两块，在固定冻结值下比较同一块的两行 | 四个余位且两行受阻、都翻向时，双方净量都为零，旧校正项两正两负 |
| 本文的接触面 $T$。含一个或两个控制点都数 | 恰好三块、无双重复用的反设，控制位属于 BC | 有 $T\ge 12$。本篇把等号收紧为下述两个点。邻点沿面连通时，[后续已证至少十四](fan-contradiction.md) |

两处的十二来自独立的求和。不能将两次出现的数字当作同一份结论。

## 一　同一张图上的两次读数

沿用[两处交点](contacts.md)中的平面五圈、有限支撑和固定五边界 $A,B,A,C,D$。把合法实现按每一点所属的 AD／BC 组分块。反设没有五邻点双重复用，恰有三块，大小比为 $2:1:1$。将大块记为 $P$，小块为 $Q,R$。以下只看[同一控制位](same-bit.md)属于 BC 的分支。两批行的行号可以不同，物理顶点和有向三角面表相同。

$$
P_{j=b}\ \longrightarrow\ Q\ \longrightarrow\ P_{j=d},
\qquad
P_{j=d}\ \longrightarrow\ R\ \longrightarrow\ P_{j=b},\qquad b\ne d.
$$

每个箭头是一次对齐色名的五步操作。两列都填满指定半块。一个控制点在第一批以 B 出发，当且仅当它在另一批以 C 出发。用 [`StarRun`](Lean/ThirteenStarRun.lean#L33) 封装实际的行映射，[`three_stars`](Lean/ThirteenStarResult.lean#L78) 从三块模型得到分支，允许循环交换块名。

把属于 $j$ 的点称为内点。一个邻点要么也是内点，要么属于 AD，下文称后者为外点。按 [`star`](Lean/ThirteenStar.lean#L40) 从面表中取出含内点的所有面，保留方向和重数。

## 二　把外圈的两个单位拆细

对 $Q$ 这一批，给有向边赋整数。两端都在分量外时，取[原边权](contacts.md)的六倍。两个内点间取零。从外点到内点时，读两点的出发列和中间块，反向取负。对 $R$ 用同一公式。

例如，内点以 B 出发且在中间块为接到 $r$ 的 D 时，若外点初始色固定，取值如下。$H$ 表示中间块里能在 B、C 间翻动，且从 $r$ 只经 AD 点与自由 BC 点可以到达的点。

| 外点中间读数 | 初始 A | 初始 D |
|---|---|---|
| 接到 $r$ 的 A | $4$ | $-2$ |
| 固定 C | $2$ | $2$ |
| $H$ | $0$ | $2$ |
| 其他 | $0$ | $0$ |

外点初色不固定时取零。完整定义见 [`riseB`](Lean/ThirteenSixEdge.lean#L22)、[`riseC`](Lean/ThirteenSixEdge.lean#L31)、[`sixEdge`](Lean/ThirteenStar.lean#L43)。这些权值是为做整数估计选的，未断言唯一性。

将三个边值按面方向相加，记作 $s_Q,s_R$。外圈没有控制点，故各批总和都是 $6\times2=12$。不碰分量的面给零。由 [`six_law`](Lean/ThirteenStar.lean#L91)，每批的读数在 $-2$ 至 $2$ 之间。正贡献的循环次序只能是

$$
(\text{固定 AD}, B,\text{固定 AD})\quad\text{或}\quad(\text{固定 AD},B,C).
$$

取正满值 2 时，B 点在中间块必须是连到 $r$ 的 D。交换两批的 B 和 C 就失去正次序。因此同一个面不可能有两个正项，也不可能有两个负项。见 [`signed_pair`](Lean/ThirteenStarPair.lean#L35)、[`sum_star`](Lean/ThirteenStarTotal.lean#L71)。

令 $m$ 为 $s_Q+s_R\ne2$ 的接触面出现数。因为每一次偏离至少损失一个整数单位，

$$
24=\sum(s_Q+s_R)\le 2(T-m)+m=2T-m.
$$

等号情形 $T=12$ 下，每面只能取 $(2,0)$ 或 $(0,2)$，各有六次。见 [`loss`](Lean/ThirteenStarBudget.lean#L44) 与 [`six_plus_six`](Lean/ThirteenStarBudget.lean#L108)。这也说明所有外点的初色都固定。每个内点至少有一个从 AD 进入的面角，因为三个点不能同属 BC，外边界上又没有内点，故有向内边一定有反向出现。见 [`before_ad`](Lean/ThirteenStarCorner.lean#L72)、[`outer_fixed`](Lean/ThirteenStarBeat.lean#L90)。

## 三　从面上的六次，退回一个顶点

固定在第一批以 B 出发的内点 $u$。一次入口指有向边 $(w,u)$ 在面表里的一次出现，且 $w$ 属于 AD。记总数为 $k(u)$。每个入口让该面在第一批得 2。不同的点不能同时领走同一个入口。因此同批任意两个不同点都满足 $k(u)+k(v)\le6$。这是 [`share`](Lean/ThirteenStarShare.lean#L93)。同一物理点即使被多条根路使用，它的时间记录仍须满足

$$
\begin{array}{c|cccccccccc|c}
\text{时刻}&0&1&2&3&4&5&6&7&8&9&10\\
\hline
u&B&C&D&B&C&D&B&C&D&B&C
\end{array}
$$

在时刻 5，从 $u$ 有一条 AD 路接到 $r$。这一结论对该批所有行成立。见 [`all_beats`](Lean/ThirteenStarBeat.lean#L74) 与 [`either_beat`](Lean/ThirteenStarBeat.lean#L80)。

### 两批分别提供了什么

对有向面 $(u,y,z)$，沿 $u$ 周围从 $y$ 走向 $z$。记 $e(z)$ 为 $z$ 是外点的指示量。第一批给出一个整数高度 $h$。在外点 $y$，取边 $y\to u$ 的新权值。在内邻点 $y$，取其 C 端边权的模六代表。只要 $y$ 不属于第一批的 $H$，代表就与外点无关。由三边相加得到

$$
h(z)-h(y)\equiv 2e(z)\pmod 6.
$$

理由是两个外点之间的边权是六的倍数。一个外点与另一个内点之间的边权在模六下只需读取该内点。具体的代表见 [`residue`](Lean/ThirteenStarDial.lean#L14)、[`rise_mod`](Lean/ThirteenStarDial.lean#L17)。

第二批里 $u$ 以 C 出发。对它的邻点记录一位 $\theta$，取法见 [`phase`](Lean/ThirteenStarPhase.lean#L12)。若邻点也是内点，记录 $u$ 在中间块是否为连到 $r$ 的 A。若邻点是外点，按 $u$ 的中间读数决定看这个邻点的组、颜色或初始 D 标记。在面上有

$$
\theta(z)-\theta(y)\equiv e(z)\pmod 2.
$$

两个外点的情形见 [`phase_ad`](Lean/ThirteenStarPhase.lean#L20)。有内邻点的情形见 [`phase_bc`](Lean/ThirteenStarPhase.lean#L37)。两批还共用外点的初色。在同一面上，第一批的内邻点是 $H$、同时第二批的 $u$ 也是 $H$，就会要求外点同时初始为 A 和 D。见 [`aligned_inner`](Lean/ThirteenStarAlign.lean#L60)。

因此令 $D=4h+6\theta$。通常 $D(z)-D(y)$ 在模十二下等于 $2e(z)$。若第一批有上述例外，仍可将同一个点周围的等式全部乘三，保留奇偶限制。乘数 $s(u)$ 在第二批的 $u$ 属于 $H$ 时必可取 1。见 [`dial`](Lean/ThirteenStarDial.lean#L25)、[`ring_step`](Lean/ThirteenStarRing.lean#L101)。

### 不借助一条假定的简单圈

把邻点的 $D$ 值记在指向 $u$ 的有向边上，反向取负。对全部面求和时，$u$ 在外圈以外，所有势差按边的正反重数消去。于是

$$
2s(u)k(u)\equiv0\pmod {12},\qquad 1\le k(u)\le6.
$$

故 $k(u)$ 只能是 $2,4,6$。若少于六，必须有例外内邻点 $v$。它在另一批以 B 出发，而它在第一批恰属于 $H$，所以交换批次后 $s(v)=1$，必有 $k(v)=6$。其他在表中出现的内邻点全都只能是这个 $v$。见 [`change_zero`](Lean/ThirteenStarSum.lean#L47)、[`ring_balance`](Lean/ThirteenStarSum.lean#L86)、[`small_or_six`](Lean/ThirteenStarSmall.lean#L43) 与 [`special`](Lean/ThirteenStarSmall.lean#L70)。

## 四　为什么两次入口也不够

假设 $k(u)=2$。上一步确定了同一个 $v$。边 $uv$ 的两侧各取一次出现，循环写成 $(u,v,a)$ 和 $(u,d,v)$。例外条件迫使 $a$ 固定为 A，$d$ 固定为 D，见 [`gap_a`](Lean/ThirteenStarSmall.lean#L89)、[`gap_d`](Lean/ThirteenStarSmall.lean#L102)。这是两个不同的入口。

沿 $a\to u$ 找反向出现 $(u,a,w)$。若 $w$ 在分量里，只能等于 $v$，又会令 $a$ 固定为 D。故 $w$ 在外面，只有 $d$ 可选。于是除了表中的这三张面，还得检查一条由真实边组成的三角形 $adv$，即使它没有在面表里单列。

在中间块 $Q$ 中，$u$ 是接到 $r$ 的 D，$v$ 属于 $H$。同时邻接两者的 $a,d$ 只能是接到 $r$ 的 A 或者也属于 $H$。三角形 $adv$ 不可能只有 BC 点，故 $a,d$ 至少一个是接到 $r$ 的 A。回看第二节的权值表，

$$
w(d,u)-w(a,u)\in\{-6,-2\}.
$$

而 $(u,a,d)$ 需要这一差在模六下等于 2。两者矛盾。见 [`third_edge`](Lean/ThirteenStarThird.lean#L28) 和 [`no_two`](Lean/ThirteenStarNoTwo.lean#L73)。

## 五　同一性带来的实际限制

每个可见点至少占四次入口，一批只有六次。一批至多有一个可见点，又因正满值面必有入口，每批恰有一个，各得六次。两批的初色交换，两个点不同。故表中只出现两个控制点，见 [`two_seen`](Lean/ThirteenStarTwo.lean#L101)。

若每个顶点的邻点沿面连通，出现过的顶点的任何邻点也都出现过。沿分量内的真实同组路传递，可见性覆盖整个分量。两个顶点同属一个连通分量，必然直接相邻。见 [`single_edge`](Lean/ThirteenStarTwo.lean#L118)。六次入口按面表计重。要得到六个不同邻点还须处理例外倍率，并逐步追踪循环次序。这一步及公共第三点的换根已在[六邻点与必经点](fan-order.md)中验证。

还有一个可直接用于排除的充分条件 [`thin_double`](Lean/ThirteenStarResult.lean#L102)。在恰好三块和上述连通条件下，逐块检查满足 [`returnsAt`](Lean/ThirteenFork.lean#L25) 的候选点和分量。若它们全属于指定的外侧 BC、接触面数均至多十二，且排除了“两端各有六次 AD 入口的单边分量”，就能推出双重复用。精确量词见 [`thin`](Lean/ThirteenStarResult.lean#L86)。此条件没有覆盖 AD 控制位、更多接触面的分量和更多块。

**方法与边界。** 用局部关系试算和线性优化探索了权值，也检查过可能的邻点次序。正式证明使用显式边函数、命题分情况及整数运算，由 Lean 核验。使用了 $A,D,B$、$A,D,C$、一个外点加两个内点等局部区分及 `simp`、`grind`、`omega`。没有把平面图构型清单、优化器结论或时间记录枚举表作为证明输入。一般四色证明仍未完成。复核指令见[研究首页](README.md)。
