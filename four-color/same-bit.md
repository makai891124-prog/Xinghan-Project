# 同一个自由位，既管去向，也管来向

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[本轮主文](two-halvings.md) · [十二项专篇](twelve-defect.md) · [交点补充](contacts.md) · [交互页](two-halvings.html) · [Lean 入口](Lean/Study.lean) · [声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv)

> 来向用一份实现作证，去向用另一份实现作证。把中间的实现也固定下来，还能把这两列分别放在不同的自由分量上吗？

在下面的三块情形中，**不能**。前一次推导只能从两个时间方向中选出至少一个。这里证明两个方向同时由同一个位决定，并且能判断该位在十步后是否翻向。

## 一　用一个可以逐行读的例子说明结论

沿用[主文](two-halvings.md)的平面五轮、有限支撑和五圈整数抵消规律 `RimLaw`。有向三角面表足够。删点图上固定边界为 $A,B,A,C,D$，把各顶点属于 AD 还是 BC 的整张读数相同的实现放在同一个块。$F$ 仍表示五步换色以及色名重新对齐。反设没有五邻点双重复用。

若恰有三个块，按大小重命名后有

$$
|P|:|Q|:|R|=2:1:1.
$$

用 $\sigma$ 表示大块 $P$ 的自由位，$c_\sigma$ 表示相应的实际着色。存在一个真实的自由分量 $j$ 和两个布尔量 $b,d$，使每个 $\sigma$ 都有

$$
\begin{aligned}
F(c_\sigma)\in Q &\iff \sigma_j=b,&
F(c_\sigma)\in R &\iff \sigma_j\ne b,\\
F^{-1}(c_\sigma)\in Q &\iff \sigma_j=d,&
F^{-1}(c_\sigma)\in R &\iff \sigma_j\ne d.
\end{aligned}
$$

这是 [`Trio.both_directions`](Lean/ThirteenFork.lean#L78)。这里 $F^{-1}$ 表示同一张图上的前驱。Lean 用“存在一个五步后精确等于这一行的起点”表达它，单射保证唯一性。具体量词见 [`Panel.pairedFork`](Lean/ThirteenFork.lean#L29)。

例如 $P$ 有 8 份实现，第二位是 $j$，取 $b=0,d=1$。那么中间一行 `101` 只能从 $R$ 来，向 $Q$ 去。五步后所在的那一份 $Q$ 实现接下来要回到 $P$，回到的那一行必须以 1 为第二位。这样就读出了第二位在十步后翻向。这里没有替其他两位编造一个配对。

### 三种允许的控制位置

令 $S$ 表示从 $r$ 只经过 AD 点和自由 BC 点的可达区域。叫作“另一侧”的位置只表示不在 $S$ 中。这个名称不假定这些位置彼此连通。

| 控制分量所在位置 | 来向与去向 | 大块中这一位过十步 | 两个小块过十步 |
|---|---|---|---|
| $S$ 中的自由 AD | $b=d$ | 每一行保持 | 各回原块 |
| 另一侧的自由 AD | $b\ne d$ | 每一行翻动 | 互换 |
| 另一侧的自由 BC | $b\ne d$ | 每一行翻动 | 互换 |

$S$ 中的自由 BC 不会是这个控制位。精确地说，证明从一处实际顶点提取一个有上述性质的分量。沿同一分量的边，能否到达 $r$ 也保持不变。两个不同自由位可以独立赋值，故不可能各自单独决定同一条非平凡二分。

**尚未排除这三种可能。** 下面给出它们被同时压缩到一位的原因。这里也没有声称表中的任何一行已经在真实反例上出现。

## 二　先固定同一批中间实现

有一个不用限制块数的结果。取一个非空索引集 $\Lambda$，每个索引选取三份实际实现

$$
c_{\phi(i)}\in P \quad\xrightarrow{F}\quad q_{\chi(i)}\in Q
\quad\xrightarrow{F}\quad c_{\psi(i)}\in P.
$$

这两次五步用同一个中间实现。只要求对每个顶点，中间这批实现包含该点在 $Q$ 中所有能出现的颜色。不同顶点可以由不同索引见证。无需大块两端的取色覆盖，也无需假设 $P$ 比 $Q$ 大。见 [`Panel.bothSteps`](Lean/ThirteenIncidence.lean#L25)。

**同位锁定。** 必有一个顶点 $u$ 属于 $P$ 的某个自由分量 $j$，使全体 $\phi(i)$ 在 $j$ 上取同一个值 $b$，全体 $\psi(i)$ 在 $j$ 上取同一个值 $d$。$u$ 的位置与 $b=d$ 的关系就是上一节的表。见 [`Panel.same_lock`](Lean/ThirteenLock.lean#L127)。这个版本甚至不要求索引没有重复。

这比“在两列各自找到一处缺失”多了一层要求。后一种表述允许两个不同位置。要让同一个位置出现，必须先把两列的方向对齐，再问它们有无公共读数。

## 三　为什么返回列需要重新标方向

在大块读两列。第一列取 $c_{\phi(i)}(u)$ 的所有可能值，第二列取 $c_{\psi(i)}(u)$ 的所有可能值。AD 的低、高分别为 A、D，BC 的低、高分别为 B、C。将第二列在 **$S$ 中的自由 AD** 上对调低、高，其余不动。具体定义为 [`Frame.twisted`](Lean/ThirteenColumns.lean#L36) 与 [`Frame.columns`](Lean/ThirteenColumns.lean#L38)。

这样做来自第四时刻的反读。沿 $Q\to P$ 的那五步，若到达时的 AD 点与 $r$ 在同一 AD 分量，第四时刻 A、C 依次对应第五时刻 A、D。若不同分量，对应次序恰好相反。由受阻路径的分离，$S$ 中已经钉住的 AD 点确实连到 $r$，自由 AD 点不连到 $r$。因此在 $S$ 内将自由 AD 的返回列对调后，整侧都可以使用同一条反读规则。

| 大块位置 | 第一列的低、高在时刻 0 | 对齐后返回列的低、高在上一轮时刻 4 |
|---|---|---|
| 另一侧 AD | A、D | C、A |
| $S$ 中 AD | A、D | A、C |
| 任何 BC | B、C | D、B |

换标只为读出那一时刻，并不交换图上任何实际颜色。相邻同组点的低、高在两列中都分别互换。沿 AD 边，是否对调返回列也同步。见 [`Frame.twist_sync`](Lean/ThirteenColumns.lean#L68)、[`Frame.link_cols`](Lean/ThirteenColumns.lean#L79) 和 [`Panel.batch_four`](Lean/ThirteenBatch.lean#L48)。

作如下反设。对每一个 AD 点及另一侧的每一个 BC 点，两列在换标后至少有一个共同值。内侧 BC 不要求这一点。记为 [`Window.overlap`](Lean/ThirteenWindow.lean#L33)。注意公共值可以由不同索引分别给出。下面导出矛盾。

## 四　沿任意一张实际三角面延续

局部约束依旧只有三种来源。

1. 同一次五步中，$D_0\iff C_2$，$C_4\iff D_2$。同一点不能同时出现 $D_0,C_4$。
2. 一端在时刻 0 属于 AC、在时刻 4 属于 BC，就在时刻 1 取 A。若相应为 BD 和 AD，就在时刻 3 取 A。这两类强制读数分别不能在同一条边两端同时发生。
3. 一张面上的三点在时刻 2 至少有一个取 C 或 D，因而某点必须出现 $D_0$ 或 $C_4$。

以上三条分别用于前五步与后五步。每条限制都在同一个索引上推，然后才取可能值集合。见 [`Panel.batch_disjoint`](Lean/ThirteenBatch.lean#L136)、[`Panel.batch_exclude`](Lean/ThirteenBatch.lean#L115)、[`Panel.batch_witness`](Lean/ThirteenBatch.lean#L147) 及 [`Panel.gate_triangle`](Lean/ThirteenIncidence.lean#L116)。这里不假设两个相邻位置的可能值可以任意组合。

### 可以手工复核的边权

每个顶点写成“$P$ 的两列编码、$Q$ 的整块编码”组成的二字串。第二个字母沿用[主文第四节](two-halvings.md)的记法。第一个字母按下面的表读。$L,H$ 分别表示只允许低、只允许高，$*$ 允许两者。此处使用**换标后**的两列。

| 大块位置 | 两列的条件 | 第一个字母 |
|---|---|---|
| 另一侧 AD | $LL,HH$ | 依次为 `A`、`D` |
| 另一侧 AD | $L*,H*,*L,*H$ | 依次为 `X`、`Y`、`Z`、`W` |
| $S$ 中 AD | 有一列只取低，或有一列只取高 | 依次为 `a`、`d` |
| 任意 BC | $LL,HH$ | 依次为 `B`、`C` |
| BC，两列合起来出现高、低两种值 | 在 $S$ 中，或在另一侧 | 依次为 `a`、`d` |
| AD | 两列都允许低和高 | 空位 |

空位不匹配下表的任何字串。公共值假设排除了 AD 上的 $LH,HL$。若有一行同时接纳有向边起点和终点，就令 $M(u,v)$ 成立。重复命中仍只计一次。

| 起点串 | 终点串 |
|---|---|
| `CA` | `BC WD ZB aD dB` |
| `dd` | `AA Dd` |
| `AB Aa DC Da` | `BB BC Ba Cd DB` |
| `AC` | `Bd CB Da dB dd` |
| `DD` | `AA BC CB` |
| `WD dA` | `CB WB ZC dB` |
| `XA` | `BB BD CB YC dB dD` |
| `dD` | `WB ZC` |
| `BA CD` | `WB XB YC ZC aB dC` |
| `XC Xd YB Yd` | `dA dD` |
| `dC dd` | `DB dD` |
| `AA CD aA` | `BB` |
| `BA aA aD` | `CB aB dC` |
| `aA` | `BD` |

令 $W(u,v)=[M(u,v)]-[M(v,u)]$。定义见 [`Gate.mark`](Lean/ThirteenWindow.lean#L104)。局部延续引理 [`Gate.advance`](Lean/ThirteenAdvance.lean#L24) 说明，若在一张有序三角面上 $M(u,v)$ 成立，则

$$
\begin{aligned}
&M(u,z),\ M(z,v)\ \text{恰有一个成立},\\
&\neg M(v,u),\quad \neg M(v,z),\quad \neg M(z,u).
\end{aligned}
$$

于是 $W(u,v)+W(v,z)+W(z,u)=0$。看一个可以直接代入的例子。若面上依次是 `CA`、`BC`、`WD`，则第一行同时允许 `CA` 指向 `BC` 和 `WD`。三条边权依次为 $1,0,-1$，面和为零。这个例子只演示查表。

五圈上的字串仍是 `AA BB aa CC DD`。这次边权依次为 $1,0,0,0,1$，总和 $2$。注意正项的位置与主文第一种边权不同。由 [`Gate.flat_index`](Lean/ThirteenDisjoint.lean#L36)、[`Panel.balance_rim`](Lean/ThirteenDisjoint.lean#L102) 和 `RimLaw` 得矛盾。于是存在实际位置使两列没有公共值，见 [`Panel.incompatible`](Lean/ThirteenDisjoint.lean#L107)。

两列非空且只用两个符号。所以在这个位置，两列各自只能取一个符号，彼此相反。钉住的点不会失去公共值。把返回列的对调还原，得到的恰好是第三节所说的方向关系。[`Panel.vertex_split`](Lean/ThirteenLock.lean#L63) 允许分别取任意两个索引来比较，[`Panel.same_lock`](Lean/ThirteenLock.lean#L127) 再把实际位置还原成一个自由位。

### 分情况的精确范围

探索这条边权时使用了局部约束试算、线性规划和整数优化。上表是显式给出的有限关系。证明中拆开 14 行的端点析取，共有 88 个有序端点组合，包含重复与不相容项。再按必要的组别、侧别和单点取色命题推理，第三点保留为变量。代码从命题定义证明每一步，无需试算文件、外部求解器、地图分类或不可避免构型表。这里仍有局部的逻辑分情况。若要求连这种分情况也去掉，尚未达到。

## 五　怎样从单向包含得到两个方向的等价

无双重复用的反设下，$F$ 是固定边界全体实现的置换。如果 $P$ 占全部实现的一半，主文由 $p,q$ 公共邻点得到的二分使 $P$ 占满一侧。其余任意一个块 $Q$ 的每一行，其前驱和后继都在 $P$。取 $Q$ 的全体实现作为索引，正好满足第二节，不必枚举这些实现。见 [`Panel.through_large`](Lean/ThirteenJointBit.lean#L78) 和 [`Panel.through_code`](Lean/ThirteenJointBit.lean#L104)。

若正好 $|P|=2|Q|$，从 $Q$ 到两端 $P$ 的对应各自为单射。所以每一端的像恰好占 $P$ 的一半。指定自由位 $j$ 的值也恰好选中一半。已经证明前者包含于后者，便得到相等。代码使用一般的 [`fill_bit`](Lean/ThirteenJointBit.lean#L24)，不借助样例总数。这个结论只需 $Q$ 每份实现的前驱、后继在 $P$ 和上述大小关系，见 [`Panel.both_directions`](Lean/ThirteenJointBit.lean#L140)。任意两块占到 $3/4$ 的等号情形可直接用 [`Panel.quarter_both`](Lean/ThirteenJointBit.lean#L150)。

恰好三块时，$R$ 填满 $Q$ 以外的另一半，所以两块同时服从第一节的四个等价式。在 $P$ 的一行走十步回到 $P$，其去向与返回行的来向是同一个小块。由此立即得到 [`Panel.returnsAt`](Lean/ThirteenFork.lean#L25) 的十步作用。

## 六　十步整数环绕仍要另算一次

上一节的边权只用来找共同的控制位。还要把它与原有的十时刻整数边权放在同一条轨迹上。

若十步前后属于同一块并且所有 BC 位都保持，实际顶点的 B、C 读数便全部复原。于是每个顶点的十时刻读数可以首尾相接。由[原来的整数环绕](Lean/TenLift.lean)，三角面和为零，五圈上的五项却各为 $2$，总和为 $10$，即按五归一化后的双绕数。[`Panel.some_bc_changes`](Lean/ThirteenMotion.lean#L31) 据此证明每一行都必须翻动某个自由 BC 位。

- 若控制位属于 AD，它无法承担这一要求。每一行必须另有不同的 BC 位翻动。这个位可以随行改变，见 [`Panel.ad_needs_second`](Lean/ThirteenMotion.lean#L86)。
- 若控制位属于 $S$ 中的 AD，两小块分别回到自己。它们每一行也各要有 BC 位翻动。若控制位在另一侧，两小块十步后互换，此时不能直接套用“回到同一块”的结论。见 [`Trio.ten_motion`](Lean/ThirteenLeaves.lean#L82)。

还有一条独立的空间限制。任取占一半的大块。某条五步过程从大块进入另一块，会使 $s$ 的一个原 B 邻点、$q$ 的一个原 C 邻点都改变所属组。这两个点的初色在整个大块内固定。所以即使从大块的另一行起步，一次保持边界的双色交换也无法实现相同的分组变化。它得同时使用 B、C，而交换这两色保持分组。见 [`Panel.separate_step`](Lean/ThirteenIsolation.lean#L29)。每一份外部实现都有来自大块的前驱，故大块的每一次单分量交换都留在其中。若有跨组双色分量在支撑内又接不到五圈，交换它就会走出大块。见 [`Panel.large_isolated`](Lean/ThirteenIsolation.lean#L66) 与 [`Panel.large_pinned`](Lean/ThirteenIsolation.lean#L82)。

## 七　现在还缺什么

三块分支不能再把去向和来向托付给两个不同分量。仍要判断表中的三种同位动作能否与所有实际换色路径相容。尤其是另一侧的 BC 位若在每行都翻动，小块就互换。此时两份相反初值会经过不同的中间分组。直接照搬[十二项专篇](twelve-defect.md)里“半程分组相同”的步骤，会在这里丢掉前提。

[交点补充](contacts.md)继续处理 BC 控制位。两张不同的半程分组可以在同一张有向面表上分别计数，共用一张面的两个非零值必然异号。合计正贡献的面出现次数恰好比负贡献多四次。尚未从路径和邻接推出这个差值的严格上界。一般四色证明仍未完成。
