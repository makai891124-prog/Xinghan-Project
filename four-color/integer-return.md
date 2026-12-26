# 多条根路径会合以后，双绕数能否落单？

**星汉计划 · 观测与四色 · 第十次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [下一轮的八项表与五个必经点](five-cuts.md) · [上一轮的六条对边](six-edges.md) · [十级闭路交互页](integer-return.html) · [Lean 总入口](Lean/Study.lean) · [声明索引](checks/proofs.tsv) · [公理审计](checks/axioms.tsv)

> 多个入口背后的路可以合并。同一个顶点不能为了配合不同的路，在同一时刻给出两种颜色。这个限制能把奇偶关系提升到哪一步？

**得到了精确的整数等式。仍未证明所有翻动前后都受阻的分量都能消去奇数倍双绕数。** 原先模二运算抹掉的整数可以从两种互斥的内边事件中分别读出，两次读数相等。保留下来的量有具体的空间位置。

| 要解释的现象 | 在同一张图上必须找到什么 |
|---|---|
| 外项非零，单翻前后都受阻 | 一个失去命中的入口。由它引出的两段 AC 路，迫使翻动前后的每一对 BD 阻挡路在该分量内经过两种不同的顶点。见 [`road_pair`](Lean/TenBarrier.lean#L54)。 |
| 内项非零，十步后本位翻向 | 一条至少十个不同顶点的简单闭路。每条边都要同时接触同侧和异侧两类三角面，整圈要经过十种层级。见 [`nonzero_coil`](Lean/TenExact.lean#L85)。 |
| 全表异侧，至多八项，单翻前后都受阻且净量非零，邻点沿面连通 | 表长正好八，净量为 $\pm10$。旧根恰好命中两个入口，其中一个丢失，另一个有两份实现共用的外部路径。见 [`oct_single`](Lean/TenOctX.lean#L268)、[`oct_pair`](Lean/TenOctXHits.lean#L135)。 |

第三行只给出必要条件。还没有构造出符合全部条件的实例，也没有排除它。八项是**外部对边出现的次数**，十级圈数的是**内部不同的顶点**，不能用 $8<10$ 直接排除混合表。

## 一、先说明同一性指什么

沿用 [Setup](Lean/ReturnMap.lean#L26)。从带五圈的图删去中心 $v$，在同一个有限支撑上固定边界 $p,q,r,s,t$ 的相对颜色 $A,B,A,C,D$。将四种颜色分成 AD 和 BC 两组。把一份着色投影成每个顶点所在的组，所有符合固定条件的合法着色合计至多有[两张分组图](Lean/CrossMask.lean#L22)。这是本路线的实质假设。

使用[有向三角面证书](Lean/ReturnFlux.lean#L17)。每个面的边都真实相邻，所有内边按重数正反相抵，余下指定五圈。涉及共同入口、六项界和最后的出口推论时，再用[邻点沿面连通](Lean/SharedLink.lean#L33)。即把某点的邻点非平凡地分成两部分时，总有一张经过它的面跨两部分。这里未从一般平面性推出这些条件。

用 $\sigma$ 表示全部自由分量的一份初始方向，$\tau=\sigma^i$ 表示只翻动自由 BC 分量 $i$ 后重新从头运行。用 $F_i(\sigma)$ 表示从十步末态读回的第 $i$ 位。**改变起点**和**十步后翻向**是两种操作。下文的受阻指[两轮五步检验均受阻](Lean/ReturnMap.lean#L55)。出口给出一次检验失败和[双重复用](Lean/Reduction.lean#L277)的见证，允许重新着色使五个邻点合计只需至多三色。

记 $g_\sigma(u,t)$ 为顶点在时刻 $t$ 的相对颜色，$D_t(u)=[g_\sigma(u,t)=D]$。方括号取零或一。$p_t^\sigma(u)$ 表示当步规定的根在当前 AC 子图里能否到达 $u$。同一起点下，所有三角面和路径读取同一份函数。两份起点的初色在 $i$ 外相同，往后的命中和颜色可以不同。省略上标时读取 $\sigma$。

把恰有一个顶点在 $i$ 的面正对它的 AD 边，按面方向记入表 $L_i$。表可重复，可分成几条闭走。把[十时刻权](ten-lift.md)沿表相加得 $N_i$，绕数为 $N_i/5$，一份双绕数对应 $N_i=10$。由 [net_sum](Lean/CoherentPulse.lean#L36)、[net_zero](Lean/CoherentCollar.lean#L32)、[net_ten](Lean/SixParity.lean#L120)，一份受阻起点满足

$$
\sum_i N_i=10,\qquad F_i(\sigma)=\sigma_i\ \Longrightarrow\ N_i=0,\qquad 10\mid N_i.
$$

于是 $\sum_i N_i/10=1$，其中至少有一项为奇数。若能证明每个单翻前后都受阻的分量满足 $20\mid N_i$，这一份起点的某个单翻邻居就必有出口。下面检查这一步的余量。

## 二、把奇偶运算丢掉的整数找回来

对邻接 $i$ 的 AD 外点 $u$，若 $D_0(u)=D_7(u)$ 称同侧，否则称异侧。判别沿 AD 边传播。同一张表上可能混有两种边。

**外项。** 令

$$
E(d,b)=D_0(d)D_6(d)(1-D_3(d))D_3(b),\quad
O_i=\sum_{(a,b)\in L_i} [a\text{ 异侧}]\,(E(b,a)-E(a,b)).
$$

**内项。** 考察有两个顶点在 $i$ 的面。沿内边先按初色 $B\to C$ 记作 $y\to z$。上一轮得到了

$$
J(y,z)=D_5(y)D_3(z)-D_3(y)p_4(z),\qquad M(y)=[g_\sigma(y,0)=B]+D_3(y)+D_5(y).
$$

当外点异侧且 $F_i(\sigma)\ne\sigma_i$，有 $J(y,z)\equiv M(z)-M(y)\pmod 2$。把 $M$ 的余数分别取成 $m_+(y)=M(y)\bmod 2$ 和 $m_-(y)=-m_+(y)$。因为同一顶点不可能在第 3 和第 5 时刻都取 D，若 $J\ne0$ 则 $M(y)$ 为偶数。于是 [`lift_mark`](Lean/TenMark.lean#L36) 给出

$$
m_\pm(y)+J(y,z)-m_\pm(z)=2K_\pm(y,z),
\qquad K_+=-[J=-1],\quad K_-=[J=1].
$$

这里的正负下标指代表的选取。反向走时把 $K$ 变号。对于按面定向循环写成 $(u,y,z)$ 的面，若 $u$ 在外且异侧，$y,z$ 在内，就把 $K_\pm(y,z)$ 计入 $I_i^\pm$。其余情况贡献零。

**重新粘合。** 同侧面沿用上一轮的传递量，异侧面用上述代表。只有一个内点的面给出外项以及势差，有两个内点的面留下 $5\cdot 2K_\pm$。沿所有面求和，跨面边的相反方向成对抵消，对边表上的顶点势差也相消。证明见 [`whole_one`](Lean/TenBalance.lean#L29)、[`whole_two`](Lean/TenMark.lean#L88)、[`transfer_loss`](Lean/TenResidue.lean#L34)。对任意长度、任意混合方式，在受阻且本位十步翻向时，得到 [`integer_balance`](Lean/TenBalance.lean#L55)、[`two_readings`](Lean/TenBalance.lean#L71)、[`odd_balance`](Lean/TenBalance.lean#L78)

$$
\boxed{N_i=10(O_i+I_i^+)=10(O_i+I_i^-)},\qquad I_i^+=I_i^-=:I_i.
$$

$$
20\mid N_i\quad\Longleftrightarrow\quad O_i\equiv I_i\pmod 2.
$$

这两种局部事件从不在同一条有向内边上同时发生。分开统计它们却得到同一整数。若把两个相等的读数再相加，就重复计量了一次。仅仅知道它们相等，仍然允许两份都为一。

## 三、内项留下的闭路长在哪里

在 $i$ 内取一条 BC 边。若它接触的三角面里，第三个顶点既出现过同侧，也出现过异侧，就把它放进[交界子图](Lean/TenInner.lean#L46)。这里没有要求每侧恰有一个面。

为什么可以只看交界？全是同侧的内边本来不计入 $I_i$。全是异侧的内边正反重数抵消。更一般地，在交界上用任意顶点势差 $\psi(z)-\psi(y)$ 替换 $K_+$，在没有同侧面的边上仍保留原值，按原来的异侧面规则求和，结果为零。见 [`inner_gradient`](Lean/TenInner.lean#L61) 和 [`fit_zero`](Lean/TenInner.lean#L91)。故若交界上 $K_+$ 是整数势差，内项就为零。若只是模二势差，内项就为偶数。见 [`inner_exact`](Lean/TenExact.lean#L44)、[`inner_mod`](Lean/TenInner.lean#L127)。

若每条闭走的积分都为零，从每个连通分量任选基点，沿路积分即可定义势。两条路的差是闭走，所以这一定义与选路无关。模二下同理。反过来，$I_i\ne0$ 迫使出现一条非零积分的闭走。沿重复顶点拆开后，至少一条简单圈仍有非零积分。若 $I_i$ 为奇数，还可要求简单圈的积分为奇数。见 [`parity_potential`](Lean/TenOdd.lean#L28)、[`odd_simple`](Lean/TenOdd.lean#L43)、[`odd_inner_loop`](Lean/TenOdd.lean#L58)。

### 从十时刻记录得到一步的长度

给每个内点一个整数 $h$。每种初色各自从上到下，取第一个适用条件。$D_j$ 表示该点在第 $j$ 时刻读到 D。

| 初色 B 的条件 | $h$ | 初色 C 的条件 | $h$ |
|---|---:|---|---:|
| $D_3$ | 0 | $D_2$ 且 $D_5$ | 9 |
| $D_5$ 且 $D_2$ | 4 | $D_2$ | 1 |
| $D_5$ | 2 | $D_5$ | 7 |
| $D_2$ | 6 | $D_3$ | 5 |
| 其余 | 8 | 其余 | 3 |

层级由同一顶点的几个时间读数决定。它与时刻编号不同。连续三个时刻的窗口给出 D 出现的间距和相邻点的覆盖约束，再用本位翻向带来的末端条件，得到 [`level_signals`](Lean/TenLevel.lean#L26)、[`level_balance`](Lean/TenLevel.lean#L67)、[`inner_tick`](Lean/TenCoil.lean#L46)

$$
\delta(y,z)=10K_+(y,z)+h(z)-h(y)\in\{-1,1\}.
$$

设圈有 $n$ 条边，$w=\sum K_+$。相加得 $10w=\sum\delta$，所以 $10|w|\le n$。若整圈缺少某一层 $k$，把层级改写为 $(h-k)\bmod 10$，其值全在 $1,\ldots,9$ 中。此时相邻两点的普通整数差就等于 $\delta$，闭路上总和为零。见 [`tick_bound`](Lean/TenCoil.lean#L76)、[`tick_flat`](Lean/TenCoil.lean#L87)。

由此得到 [`inner_ten_cycle`](Lean/TenCoil.lean#L107) 和 [`nonzero_coil`](Lean/TenExact.lean#L85)。即使内项是一个非零偶数，也必须存在一条简单交界圈，至少十个不同顶点，十个层级全经过。若恰有十条边且积分非零，十次步进必同号。[交互页](integer-return.html)可以把走法改成反向、折返或两圈，比较 $w$ 和 $\sum\delta$。图示没有断言某条抽象层级序列已经能嵌入完整受阻图。

只要全表同侧或全表异侧，或交界内没有长度至少十的简单圈，或全分量内缺一级，内项就严格为零。见 [`uniform_inner`](Lean/TenDivide.lean#L29)、[`inner_vanish`](Lean/TenExact.lean#L116)、[`light_zero`](Lean/TenDivide.lean#L58)。尤其，分量是一棵树时，对边表再长也不会有内项。

## 四、不把多个入口分派给彼此独立的路

固定 $\sigma,\tau$ 都受阻。横向二色指从 AD、BC 两组各取一色，例如 AC 或 BD。两块假设下，一份受阻记录就能限制同边界的**所有**合法实现。支撑内的任意横向二色分量都必须接触五圈。在固定条件下做允许的 Kempe 交换，两份合法实现互相可达当且仅当分组图相同。见 [`stuck_no_cross`](Lean/TenGateXAll.lean#L28)、[`all_pinned`](Lean/TenGateXAll.lean#L73)、[`access_same_mask`](Lean/TenGateXAll.lean#L85)。

这里还有一个可以独立使用的推论。删去同一组内任意一批自由分量，若留下一个非空、不触固定边界、对剩余横向二色邻接封闭的区域，至少有一个被删分量用两种颜色接触它。否则可以同时翻动所有只用所需颜色接触的分量，封死整个区域，与上一段矛盾。见 [`separated_pair`](Lean/TenGateXCut.lean#L77)、[`twin_neighbors`](Lean/TenGateXCut.lean#L130)。这个论证允许几条路在区域内完全重合。

### 一个丢失的入口如何限制每一对阻挡路

若 $O_i\ne0$，表上有一次 $E(d,b)=1$。在 $\sigma$ 中 $b$ 被时刻零的 AC 根 $p$ 命中，在 $\tau$ 中它仍属于 AC 却已不能从 $p$ 到达。由上述边界接触性，它此时从另一端 $s$ 可达。于是可以分别在两份实现中取

$$
p\xrightarrow[\sigma]{AC} b,\qquad s\xrightarrow[\tau]{AC} b .
$$

任取旧实现和新实现中各一条从 $q$ 到 $t$ 的 BD 路，记为 $R,S$。把两段 AC 路在同一个 $b$ 拼接成底图中的 $p$ 到 $s$ 的路。五圈上端点交错，平面性迫使它与 $R,S$ 分别相交。同一实现的 AC 与 BD 互斥。交点因此只能落在另一份实现的 AC 段上，而且必在起始颜色改变的 $i$ 内。见 [`dual_root`](Lean/TenCrossX.lean#L85)、[`event_roots`](Lean/TenCrossX.lean#L160)、[`cross_trap`](Lean/TenCrossX.lean#L121)、[`event_bd`](Lean/TenCrossX.lean#L177)。

| 路 | 在 $i$ 内必经过的点 | 旧色 | 新色 | 对应的时刻零命中 |
|---|---|---|---|---|
| 新 BD 路 $S$ | $y$ | C | B | $p_0^\sigma(y)=1$ |
| 旧 BD 路 $R$ | $z$ | B | C | $p_0^\tau(z)=0$ |

$y\ne z$。量词是**同一个失去的入口，任意一对阻挡路，各自存在交点**。不同路径可以共用交点，也可以改变交点。没有证明两点相邻，更没有假设一条入口对应一条独占路径。若邻点沿面连通，还存在另一个入口，两份实现共用从 $p$ 到该入口且不经过 $i$ 的同一段 AC 路。见 [`road_pair`](Lean/TenBarrier.lean#L54)、[`outer_bypass`](Lean/TenBarrier.lean#L88)。

反过来，只要旧 BD 路中有一条经过 $i$ 的点在新实现中全被命中，或新 BD 路中有一条经过 $i$ 的点在旧实现中全未被命中，就有 $O_i=0$。允许路完全绕开 $i$，也允许它穿过 $i$。见 [roadEscape](Lean/TenBarrier.lean#L66)、[`only_inner`](Lean/TenBarrier.lean#L82)。

## 五、把入口的重数计入外部长度

这一节限于**全表异侧**，且 $N_i\ne0$，原起点和单翻起点都受阻。令 $m=|N_i/10|$。沿 $L_i$ 的每条有向边，只看起点。$H$ 计旧实现被时刻零根命中的次数，$C_*$ 计两份实现都命中的次数，均保留重数。共同命中不要求两条路相同。由 [`six_budget`](Lean/TenOctX.lean#L146)、[`four_budget`](Lean/TenOctXHits.lean#L73)、[`loss_budget`](Lean/TenOctXHits.lean#L162)，

$$
6m+2C_*\le |L_i|,\qquad 4m+2H\le |L_i|,\qquad m\le H-C_*.
$$

第一个界的证明把异侧有向事件乘六，再加上由两端时间记录和共同命中决定的势差。每条边上，这个量的绝对值加两端的共同命中指示量，至多为一。全表相加，势差抵消，每个共同命中的起点又作为终点出现一次。第二个界换成四倍权并计所有旧命中。第三个界使用每个事件必有一端失去命中这个事实，分别沿正反方向估计。

加入邻点沿面连通，[`dual_minimum`](Lean/TenOctX.lean#L260) 给出 $C_*\ge1$。于是 $|L_i|\le8$ 时

$$
8\ge6m+2C_*\ge8,\qquad m=1,\quad C_*=1,\quad H=2 .
$$

[`oct_pair`](Lean/TenOctXHits.lean#L135) 把次数变回真实顶点。表上只有两个不同的旧命中入口 $b,z$。$b$ 失去命中，$z$ 有共同外部路径。多次经过同一入口不能再解释这两个名额。这个等号情形仍然要满足第四节对**每一条**阻挡路的限制。

## 六、把局部命题接回总绕数

给一份受阻起点，邻点沿面连通。由 [`boundary_alternative`](Lean/TenDivide.lean#L97)，存在一个十步后翻向、$N_i=20r+10$ 的分量。单翻它能找到出口，或者它仍受阻、对边表至少八项且落在以下两种情形之一。互斥性只针对奇偶性，偶数项也可能非零。

| 外项 | 内项 | 若这一支成立 |
|---|---|---|
| 奇 | 偶 | 任意一对 BD 阻挡路均被第四节的两类点截住。 |
| 偶 | 奇 | 表必混合，存在十级简单交界圈，而且可以选到一条 $K_+$ 积分为奇数的圈。 |

单个分量的 [`odd_fork`](Lean/TenDivide.lean#L86) 本身不要求邻点沿面连通。这张表是必要条件，还未证明其中哪一支在真实平面图上能实现。

**一个足以退出的条件。** 只要一份起点 $\sigma$ 满足下列要求，就能得到双重复用。对于每个至少八项且 $\sigma^i$ 仍受阻的分量，同时给出

1. 第四节的一条 BD 路，避开该路对应的指定命中类型。
2. 全表同侧或全表异侧、分量内部缺一个层级、交界子图无十条边以上的简单圈，三者至少一个成立。也可以直接证明整个分量没有这样的长圈。

第一条使外项为零，第二条使内项为零。十步保向的分量本来就净量为零。故在两份均受阻时，[`roads_zero`](Lean/TenDivide.lean#L69) 得到 $N_i=0$。短表已有[六项归零](Lean/SixLimit.lean#L71)，这与总量为十相冲突。[条件定义](Lean/TenDivide.lean#L111)、[`roads_exit`](Lean/TenDivide.lean#L115)、[`roads_double`](Lean/TenDivide.lean#L128) 把结论写成原起点或某个单翻邻居有出口，进而推出双重复用。这里没有断言任意给定的图都能提供这两份证书。

### 下一次可以检验什么

抽离方向以后，两个计数相等仍容许它们同为奇数。重新加入邻接以后，内项只能由两类面交界上的闭路支持。重新加入根的可达性以后，外项要求所有阻挡路都经过指定的点。保留这两个条件的具体位置，才有机会检验它们能否共存。

一个较小的目标是八项全异侧的等号情形。固定失去的 $b$ 和保留的 $z$，追踪每条从 $s$ 到 $b$ 的新 AC 路在进入分量前最后经过的外点，再检查这个外点的其余时刻是否允许旧 BD 路通过。混合表的另一个目标是沿十级圈同时追踪两侧第三点的 AC 可达性。两者都需要从图上的真实路径推出额外等式。直接假设入口间有一一配对，或假设第十时刻颜色已经复原，都会把待证条件预先写入前提。

**校订。** 上一轮[六角交互页](six-edges.html)曾直接拿第 0 列接在第 9 列之后读末步命中。由 [ad_stay](Lean/SharedHub.lean#L76)，外点回到原分组时能否回到原色还涉及末步命中。页面现把末步列为待定。六项表的 Lean 证明不依赖那项显示假设。

---

本轮新增 16 个 Lean 模块、84 条定理及辅助引理。四色子项目累计 2,130 条。使用 Lean 4.37.1 与 Std。探索中用过局部时间记录的有限试算和线性关系寻找候选势。正式证明逐项核验条件，使用 `simp`、`grind`、`decide`、`omega` 等策略，不枚举平面图构型库，不依赖局部试算结果或交互页数据。一般四色证明仍未完成。[复核方法](README.md#怎样复核) · [整数等式](Lean/TenBalance.lean) · [交界圈](Lean/TenCoil.lean) · [路径截集](Lean/TenBarrier.lean) · [总体推论](Lean/TenDivide.lean)
