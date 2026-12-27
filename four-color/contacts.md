# 同一张面能给两条分支各贡献一个正单位吗？

> [沿相邻面继续推演](star-flux.md)得到另一组边权和更细的计数。三块情形的 BC 控制分量至少接触十二次面。若取等，可见控制点每批恰好一个。另加邻点沿面连通时，整个分量只剩一条边。

**星汉计划 · 观测与四色 · 第十三次推演，第二份补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[本轮主文](two-halvings.md) · [十二项专篇](twelve-defect.md) · [同一个自由位](same-bit.md) · [交互页](two-halvings.html) · [Lean 入口](Lean/Study.lean) · [声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv)

**不能。** 在这里讨论的 BC 分支中，每个小块要求两个净正单位。一张面若两边都取非零值，符号一定相反。因而两批贡献放回同一张有向面表后，至少有四次面出现只给一边贡献正单位。路径合并和反复经过同一顶点都允许。

还可读出贡献发生的位置。大块的同一个自由 BC 分量上有两个不同的顶点，分别在两个小块中沿 AD 接回 $r$，每个顶点在自己的那一批十步过程中都被锁定成同一段记录。

**范围。** 沿用[主文](two-halvings.md)的平面五圈、有限支撑与固定边界，反设没有双重复用。下文研究恰好三张 AD／BC 分组图、大块的分支位属于 BC 的必要条件。交点定位只需 `RimLaw`，按面出现次数计数另取一份有向三角面表 `Surface`。这些条件尚未推出矛盾。此处的四次面出现与[十二项问题](twelve-defect.md)中剩余的四个对边位置属于不同的表。

## 一　交换同一个自由位，哪些信息仍然可用

把大块记成 $P$，两个小块记成 $Q,R$。$F$ 表示走五步并对齐色名。指定小块 $Q$，以它的所有实现 $η$ 作索引，

$$
P_{ι(η)} → Q_η → P_{κ(η)}.
$$

每个箭头都是一次真实的 $F$。由[同位分支定理](same-bit.md)，存在大块内的一个自由分量 $j$，在本支属于 BC，位于从 $r$ 通过 AD 与自由 BC 到不了的那一侧。去 $Q$ 的所有出发行恰为 $σ_j=b$，从 $Q$ 返回的所有行恰为 $σ_j=d$，其中 $b≠d$。经 $R$ 的往返恰好对调。下面先只看经 $Q$ 的一批。

- 在 $j$ 外的一个顶点，任取一个大块实现，单独把 $j$ 设为 $b$ 或 $d$ 都保留这个点的取色。两列的单点取色集合都等于整块的取色集合。见 [`Panel.row_off`](Lean/ThirteenCutPair.lean#L56)。
- 在 $j$ 上，同一列的每行取色相同，两列恰为 B、C 的两种朝向。凡是邻点，或者同属 $j$，或者属于同侧的 AD。见 [`Panel.row_marked`](Lean/ThirteenCutPair.lean#L89)、[`Panel.adjacent_row`](Lean/ThirteenCutPair.lean#L108)。
- 每次在边上、面上传递时间约束时保留原来的行索引。见 [`Panel.leg_of_batch`](Lean/ThirteenTravel.lean#L46)。只为一个顶点改动的见证不能擅自拿去同时满足整张面。

## 二　原计数只改一类有向边

先用[主文](two-halvings.md)的两块整数边权 $W_{PQ}$。下面用两字母描述一个点在大块出发列、中间块的取色。大写 A、D 还表示在相应块中位于 $r$ 的另一侧，小写 a、d 表示在 $r$ 所在的固定 AD 分量。B、C 在这里只表示相应列中锁定的单色。

令 $L(u,v)$ 表示 $u$ 的读数为 AC，$v$ 属于 $j$ 且读数为 CB。定义

$$
W^Q(u,v)=W_{PQ}(u,v)+[L(u,v)]-[L(v,u)].
$$

方括号内成立取 1，否则取 0。$W_{PQ}$ 仍使用整块读数，只有修正项使用出发列。五个边界点都没有自由标签，所以外圈和仍为 $2$。见 [`Panel.adjust`](Lean/ThirteenChord.lean#L28)、[`Panel.chord_rim`](Lean/ThirteenChord.lean#L48)。

把三条有向边权相加，得到一张面的环量 $s_Q$。不碰 $j$ 的面由原引理相消。碰到 $j$ 的面上，由出发列恢复整块时，把局部的 BC 单色放宽为 B、C 两色。读取返回列时，把 B 和 C 交换。这两步在相邻面上共用同一个顶点函数。见 [`Panel.near_shape`](Lean/ThirteenChord.lean#L61)。

若一条边被正向标记，第三点或者让标记从另一边延续，或者使它停在一个能接到 $r$ 的 D 上。后一情形只有一条边带标记，环量恰为一个单位。反向读面，单位反号。见 [`ViewPair.continue_or_contact`](Lean/ThirteenContinue.lean#L44)、[`ViewPair.patch_curl`](Lean/ThirteenCurl.lean#L100) 和 [`Panel.spin_law`](Lean/ThirteenSpin.lean#L66)。

## 三　把第三点和对边两端拉回十个时刻

正面沿循环次序记成 $(u,v,z)$，其中 $z$ 是交点。负面先反向。为便于核对，表中字符串只列 $0,…,9$，中间空格分开前后五时刻。每一步的色名都按当时的轮位置重新对齐。

| $u$ 的两列 | $v$ 的两列 | $u$ 的十时刻 | $v$ 的十时刻 |
|---|---|---|---|
| AC | Da | `AAADB CADBC` | `DBCAA ADBCA` |
| AC | CB | `AAADB CADBC` | `CDBCD BCAAD` |
| Aa | DB | `ADBCA AADBC` | `DBCAD BCAAA` |
| CC | DB | `CAADB CDBCD` | `DBCAD BCAAA` |

四行的 $z$ 都是 Bd，记录都是 **`BCDBC DBCDB`**，第十步终值另读为 **C**。它在时刻 0、5、10 分别是 B、D、C。中间的 D 在每份中间实现中都能沿实际 AD 分量走到 $r$。这里的字母 d 专指这个固定 D，不包含主文中也编码为 d 的自由 BC。

以第二行为例，$v$ 前五个时刻从 C 到 D，单看它自身，`CAAAD` 与 `CDBCD` 都满足逐步规则。然而 $u$ 在时刻 1 已是 A，两点相邻，$v$ 无法再取 A。这个约束迫使 $v$ 选择后者。另两种歧义也由同一行的第 1 或第 3 时刻化解。见 [`firstArc.forced`](Lean/ThirteenRecords.lean#L32)、[`ViewPair.read_pair`](Lean/ThirteenRecords.lean#L68) 与 [`Panel.ended_trace`](Lean/ThirteenCrossing.lean#L43)。

真正重要的量词是**先选面，再对这一批的每一行读同一张面**。交点和两个端点都不随行号变化。表中列的是必要关系，尚未断言四种都能在真实平面图中实现。

## 四　两次复用，两个不同的结论

### 交点可以是同一顶点吗

五边界和为 2，若处处延续就会与 `RimLaw` 矛盾。所以经 $Q$ 的一批必有一处终止，见 [`Panel.crossing`](Lean/ThirteenCrossing.lean#L89)。对 $R$ 也用一次。

设得到的交点是 $z_Q,z_R$。在大块去 $Q$ 的一行，它们必须依次读作 B、C。换到去 $R$ 的一行，读成 C、B。因为它们确属同一个自由分量，所以两点在原图上有同组路相连，而且不可能重合。见 [`Panel.cross_both`](Lean/ThirteenTwoRoots.lean#L34)、[`Trio.two_roots`](Lean/ThirteenTwoRoots.lean#L93)。两条 AD 路分别在 $Q$ 和 $R$ 中读取，未假定两条路点不相交。

### 同一张有向面能被两边复用吗

从上表去掉中间列，只保留大块出发时三点的颜色。正单位的循环次序只能是

$$
(A,D,B),\qquad(A,C,B),\qquad(C,D,B).
$$

第一种只有一个 BC 点，换到另一批后 B 变成 C，缺少正单位所需的 B。后两种都有 B 和 C，交换它们就反转循环次序。若其中一个 BC 点有控制标签，另一个与它相邻的 BC 点也有这个标签。故两批不可能同时在这张面上为正。同理，反向后也不能同时为负。见 [`Frame.order_exclusive`](Lean/ThirteenSharedFace.lean#L37)、[`Panel.no_same_sign`](Lean/ThirteenSharedFace.lean#L84)。

分别在同一张有向面表上求和。内边按正反重数抵消，每边的外圈和为 2。于是

$$
s_Q+s_R∈\{-1,0,1\},\qquad
\sum_{T}(s_Q(T)+s_R(T))=4.
$$

因此合计正一次的面出现数，恰等于合计负一次的面出现数加四。合计非零的面只在一边取非零值。见 [`Panel.signed_contacts`](Lean/ThirteenSigned.lean#L70)、[`Panel.four_occurrences`](Lean/ThirteenTogether.lean#L79)。若同一几何三角形在输入表中出现多次，这个结论仍然按表计数。**不能由此数出四个不同顶点，也不能把四次正贡献均摊给两个小块。**

## 五　证明边界与下一处检验

这次先用局部试算和线性优化寻找修正项，正式证明只使用写明的关系与真实轨迹。局部延续引理按修正后标记两端的 14 组析取代换，保留第三点为变量。没有把地图或时间记录枚举表送入 Lean。形式化仍有命题分情况、`simp`、`grind` 与整数算术。复核见[研究首页](README.md)。

剩余问题可以表为一个具体的计数目标。在真实底图上，能否沿控制分量继续传递上表的三条记录，给所有只在一边终止的正面找到反向配对，或证明正负差小于四？在同一顶点周围可能有多张不同的面。仅凭两个交点不同，尚得不到这个上界。AD 控制位和更多分组图的情形也仍未解决。
