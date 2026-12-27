# 十步回到同一块，为什么必有同一位翻向？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次推演](two-halvings.md) · [十二项](twelve-defect.md) · [同一控制位](same-bit.md) · [AD 分隔与十级圈](ad-wall.md) · [Lean 入口](Lean/Study.lean)

> 从每一份记录里各自找一个变化的位置，和先选好一个位置再看全部记录，相差一个量词。能用同一个三角面的两个方向把它补上吗？

**在恰有三块的反设下，可以。** 保留平面五圈、有限支撑、固定边界 $A,B,A,C,D$ 与支撑外取色，面表内部边正反成对，并要求闭走可由三角形生成。假设没有五邻点双重复用。同边界的全部合法实现恰好给出三张 AD／BC 分组图，记大块为 $P$，另外两块为 $Q,R$。沿用每五步移动后对齐色名所得的映射 $F$。

1. 存在一个自由 BC 分量 $k$，对大块的**每一份**实现 $\sigma$，十步后回到大块，$k$ 都翻向。见 [`fixed_control`](Lean/ThirteenInnerEvery.lean#L67)、[`allFlip`](Lean/ThirteenInnerTwin.lean#L64)。
2. 全部实现上有四个等大的相位，$F$ 把每一相送入下一相。若 $F^n(c)=c$，则 $4\mid n$。按五步分组的完整回返至少二十步，可能更长。见 [`three_clock`](Lean/ThirteenInnerClock.lean#L83)、[`four_divides`](Lean/ThirteenInnerClock.lean#L65)、[`clock_parts`](Lean/ThirteenInnerEqual.lean#L92)。
3. 若决定去向的位 $j$ 属于 AD，$k$ 可取上篇的分隔分量。对每个小块都能找到两个不同的真实顶点，它们在大块中可以沿 AD 接通，在对应小块中也能沿同一个自由 BC 分量接通。**留在两个集合的交集里却接不通。** 见 [`paired_gaps`](Lean/ThirteenInnerTwin.lean#L54)、[`overlap`](Lean/ThirteenInnerLimit.lean#L86)。

第一、二条不需要邻点沿面连通。加上该条件，[`three_split`](Lean/ThirteenInnerResult.lean#L68) 把第三条与 BC 控制位的[十四次接触面下界](fan-contradiction.md)合在一起。尚未排除全部三块情形。

## 一　选定的分量该在哪里找

[同位结论](same-bit.md)已把三块的大小限制到 $2:1:1$。每一份 $P$ 实现经过五步到小块，再五步回到 $P$。若控制位 $j$ 属于 BC，它本身每次都翻向。以下处理控制位属于 AD 的情形。

固定小块 $Q$，所有运行按中间行 $\eta$ 编号。两端 $\iota\eta,\kappa\eta$ 分别一一填满 $P$ 的一个半块。这个半块只固定 $j$，自由 BC 位 $k$ 仍有两个等重的选择。$k$ 是隔开 $j$ 与五圈的同一分量，另一个小块 $R$ 也用它。这里不假设两头的 $k$ 同向或反向。

只看两个端点都在 $k$ 的三角形。沿用[上篇](ad-wall.md)的侧别，$r$ 侧指在 $P$ 中只经 AD 点和自由 BC 点能接到 $r$。三角形的第三点必属 AD。按第三点将面出现分三类。

| 第三点在 $P$ 中的身份 | 在 $r$ 侧 | 在另一侧 |
|---|---|---|
| 属于 $j$ | 外表 | 内表 |
| 固定 AD | 内表 | 外表 |
| 其他自由 AD | 余项 | 余项 |

内外是给两种计数所取的名字，分别见 [`inward`](Lean/ThirteenInnerSide.lean#L41)、[`inside_split`](Lean/ThirteenInnerSide.lean#L44)。不要求分隔圈唯一，第三点可以重复，同一条边也可以出现多次。

## 二　两张表如何各自保留两份净量

在 $P$ 的全零行中，令 $M(a)$ 为顶点 $a$ 是否读 B 的指示数。沿 $k$ 内相邻边它交替变化。记 $A(a),D(a)$ 为 $a$ 在小块 $Q$ 中分别读外侧固定 A、D 的命题。对 $\delta=0,1$ 分别设

$$
U_\delta(a)=[A(a)\land M(a)=\delta],\qquad
T_\delta(a,b)=U_\delta(a)[D(b)]-U_\delta(b)[D(a)].
$$

**无论沿哪个方向读边，都在 A 端判断极性。** 这保证 $T_\delta$ 反对称。再令 $S_\delta(a,b)=T_\delta(a,b)+U_\delta(b)-U_\delta(a)$。见 [`testAD`](Lean/ThirteenInnerPolar.lean#L11)、[`shiftedAD`](Lean/ThirteenInnerPolar.lean#L14)。

外表按面的循环方向读边。上篇五级数记作 $H_5$，边权记作 $W$，已知 $\sum W=2$。令 $E_\delta$ 表示该点在 $Q$ 中不属自由 AD，且 $(H_5-M)\bmod 2=\delta$ 的指示数。在每次外表边出现上有

$$
2S_\delta(a,b)=W(a,b)+E_\delta(b)-E_\delta(a).
$$

这是十级读数在一道切口上的拆分。对非自由 AD 的端点，$5W+\Delta H_5=\pm1$，$\Delta M=\pm1$，代入即得。自由 AD 情形两端同属自由 AD，各项为零。外表上任意势差相消，故 $\sum S_\delta=\sum T_\delta=1$。见 [`page_balance`](Lean/ThirteenInnerPolar.lean#L53)、[`half_edge`](Lean/ThirteenInnerHalf.lean#L58)、[`half_word`](Lean/ThirteenInnerHalf.lean#L75)。

现在把内表按**面循环的反向**读边。为免预设每条外表边都正好配一条内表边，在整幅图上引入一份反对称边权。

- 两端都在 $k$ 时，记 $T_\delta(a,b)$。
- 从 $k$ 上的 $a$ 走到 $k$ 外且不属于内表第三点类型的顶点，记 $U_\delta(a)$。反向取负。
- 其余记零。

逐面相加。只有一个 $k$ 点时，另两点相邻且都属 AD，对内表身份的判断相同，两个进出项相消。有两个 $k$ 点时，外表面给 $S_\delta$，内表面给反读的 $T_\delta$ 的负值。余项中，只要一端读外侧 A，另一端就必读外侧 D，故 $S_\delta=0$。五圈上没有 $k$ 点，总边权为零。见 [`carry`](Lean/ThirteenInnerCarry.lean#L56)、[`free_third`](Lean/ThirteenInnerAD.lean#L20)、[`one_carry`](Lean/ThirteenInnerFace.lean#L66)、[`two_carry`](Lean/ThirteenInnerFace.lean#L46)、[`carry_total`](Lean/ThirteenInnerClose.lean#L72)。

于是得到 [`inside_total`](Lean/ThirteenInnerClose.lean#L93)，对两种极性各有

$$
\sum_{\text{内表，反读}} T_\delta=\sum_{\text{外表，正读}} S_\delta=1.
$$

每种极性都能抽出至少一个真实正项，见 [`inner_at`](Lean/ThirteenInnerGate.lean#L70)。仍允许多余的正负项成对出现。

## 三　同一个第三点怎样接通出发列和返回列

取内表中一个有贡献的面，把读外侧 A 的端点叫 $a$，外侧 D 的叫 $b$，第三点叫 $d$。以下推理同时适用于正负两种出现。由三点读数与两段时间限制，$d$ 在 $Q$ 中必须是外侧自由 BC 点，见 [`innerFace`](Lean/ThirteenInnerGate.lean#L41)、[`inside_gate`](Lean/ThirteenInnerGate.lean#L99)。它在 $P$ 出发列上的读数固定。逐行可以证明

| $P_{\iota\eta}(d)$ | $Q_\eta(d)$ | 同一行中被迫成立 |
|---|---|---|
| A | C | $P_{\iota\eta}(a)=B$ |
| A | B | $P_{\kappa\eta}(a)=B$ |
| D | B | $P_{\iota\eta}(a)=B$ |
| D | C | $P_{\kappa\eta}(a)=B$ |

表中一行不能向另一行借第二段。见 [`inner_choice`](Lean/ThirteenInnerChoice.lean#L55)、[`inner_row`](Lean/ThirteenInnerRow.lean#L10)、[`signal_cases`](Lean/ThirteenInnerSignal.lean#L58)。固定第一列后，第二列的两个事件互补，各占一半。第三列两种事件也各占一半。有限等重包含就是相等。设 $m$ 是 $d$ 在 $Q$ 的自由位，则有两个标定值 $\beta,\gamma$ 使每一行都满足

$$
(\eta_m=\beta)\ \Longleftrightarrow\ ((\iota\eta)_k=\gamma),\qquad
(\eta_m\ne\beta)\ \Longleftrightarrow\ ((\kappa\eta)_k=\gamma).
$$

因此 $(\kappa\eta)_k=\neg(\iota\eta)_k$。并且另一处有贡献的面若指向另一个 $m'$，单独翻 $m$ 会同时改变和保持 $(\iota\eta)_k$，矛盾。故**同一个小块的所有内表非零项共用同一个 $m$**。见 [`anti_of_face`](Lean/ThirteenInnerAnti.lean#L50)、[`wall_flip`](Lean/ThirteenInnerAnti.lean#L86)、[`one_middle`](Lean/ThirteenInnerUnique.lean#L69)。对另一个小块重复论证，仍用 $P$ 的 $k$。两批合在一起覆盖全部大块行，见 [`all_flip`](Lean/ThirteenInnerTwin.lean#L77)。没有把两个小块的 $m$ 混为一位。

## 四　共用同一个点的代价

取两种极性的正项，第三点分别为 $d,w$。在固定一行 $\eta$ 中，记

$$
B_\eta(z)=\big[P_{\iota\eta}(z)=A\ \Longleftrightarrow\ Q_\eta(z)=C\big].
$$

由上表与翻向结论，$B_\eta(d)$ 等于其 A 端在出发行中读 B 的指示数。两处 A 端同属 $k$ 且极性相反，每份出发行中也相反。故 $B_\eta(d)\ne B_\eta(w)$，特别是 $d\ne w$。见 [`read_parity`](Lean/ThirteenInnerParity.lean#L66)、[`opposite_readings`](Lean/ThirteenInnerParity.lean#L78)。

两点在 $P$ 中属于同一个 AD 分量。若内表第三点都在 $j$ 上就沿 $j$ 连接，若都在 $r$ 侧固定 AD 上就接到 $r$。因它们贴着同一可通行的 $k$，两种情况不能混用。两点在 $Q$ 中同属 $m$，也能接通。见 [`same_walk`](Lean/ThirteenInnerWays.lean#L82)、[`tag_walk`](Lean/ThirteenInnerWays.lean#L50)。

但在同时属于 $P$ 的 AD 和 $Q$ 的 BC 的边上，两个判断各自对调，等价关系不动，故 $B_\eta$ 沿路不变。于是每条 $P$ 的 AD 接路都经过一个 $Q$ 的 AD 点，每条 $Q$ 的 BC 接路都经过一个 $P$ 的 BC 点。两类路径可以相交、合并、分开、重走。见 [`parity_walk`](Lean/ThirteenInnerMeet.lean#L60)、[`cross_gap`](Lean/ThirteenInnerMeet.lean#L76)、[`separate_points`](Lean/ThirteenInnerLimit.lean#L67)。

这还给出一个有条件的出口。若每个候选大块与至少一个小块都满足 [`joinedOverlap`](Lean/ThirteenInnerLimit.lean#L49) 的交集连通条件，且所有可能承担全体翻向的外侧自由 BC 控制位接触面都少于十四次，则在邻点沿面连通等条件下有双重复用。精确量词见 [`joinedShort`](Lean/ThirteenInnerResult.lean#L77)、[`joined_double`](Lean/ThirteenInnerResult.lean#L87)。目前没有证明交集连通在一般平面图上自动成立。

## 五　把时间读成四相

在上述固定的 $k$ 上取一个真实顶点 $a$。即使当下在小块，下一次 $F$ 已回到大块，因此可以一致读表。

| 当前实现 | 查看顶点 $a$ 的时刻 | 读 B | 读 C |
|---|---|---:|---:|
| 属于 $P$ | 当下 | 0 | 2 |
| 属于 $Q$ 或 $R$ | 下一次 $F$ 之后 | 3 | 1 |

若现在是相位零，五步后到了小块。再过五步 $a$ 必读 C，因此在小块时相位为一。另三处同理。见 [`fourPhase`](Lean/ThirteenInnerTime.lean#L66)、[`phase_advance`](Lean/ThirteenInnerTime.lean#L73)。由归纳，任意 $n$ 轮之后相位增加 $n\bmod 4$。有限集合上 $F$ 单射，所以四个相位的大小沿圈依次不减，只能全相等，见 [`phase_size`](Lean/ThirteenInnerEqual.lean#L80)。

相位回零只说明这一次观测复原。其余自由位仍可能改变。[下一篇](ad-return.md)利用两条连接路的共同端点排除了 AD 控制位改变的情形，又在控制位同向时从接点间的开路上读出奇数净量。

验证入口见 [Study.lean](Lean/Study.lean)。代码保留布尔与有限颜色的局部分支，用整数等式、等重事件和路径归纳推出全表结果。未使用地图分类表或外部计算结果作为证明前提。
