# 两根之间，哪一处交点不能绕开？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [主文](two-halvings.md) · [原十二项](twelve-defect.md) · [接触面计数](star-flux.md) · [Lean 入口](Lean/Study.lean) · [声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv)

取一条 BD 阻挡路，删掉一段，换另一段，再绕回来。怎样证明有个点始终无法避开？把允许走的顶点任取成集合 $U$。只要它能承载一条 BD 路，就得含有那个点。这样可以一次处理所有改道和复用。

沿用[接触面计数](star-flux.md)的三块反设、BC 控制位、定向面表和邻点沿面连通条件。**数到十二张接触面时，每一端各有六个不同的外邻点。在两行只翻控制位的初值里，每一条 BD 阻挡路都必须经过当行的 B 端。控制边上初色为 A 的公共第三点必换根，通向它的所有相应 AC 路都必须经过当行的 C 端。** 见 [`forced_pair`](Lean/ThirteenStarForced.lean#L78)。

这给出了三块分支的必要条件。仍未排除这种单边分量。原问题中的十二个对边位置另见[四个余位的精确计数](exact-slots.md)，两种十二的计数对象和假设均有区别。

## 一　先把六次读数钉在六个顶点上

大块为 $P$，两小块为 $Q,R$。前文已证明控制分量只剩一条边 $uz$。去 $Q$ 的这批行在 $u,z$ 依次读 B、C，去 $R$ 的这批恰好反过来。控制位为 $j$。每一批做完两次五步都返回大块，位 $j$ 翻转。以下讨论的颜色名都经过每步的重新对齐。

绕 $u$ 读三角面。取 $z$ 为起点，给每个邻点赋一个模十二的值。每次走到外面一个 AD 邻点时加二，走回内点时加零。若已经走了 $k$ 个外点就回到 $z$，则 $2k\equiv 0\pmod{12}$。因此未走满六个不可能提前返回。起步后的六个值与起点之差依次为

$$
2,\quad 4,\quad 6,\quad 8,\quad 10,\quad 0\pmod{12}.
$$

这六个外点两两不同，因为每个物理顶点只有一个值。最后一个与 $z$ 同余，所属分组却不同。前文已数得恰有六次 AD 入边，所以每个外点恰好占一次，标为 $y_1,\ldots,y_6$。按循环次序有

$$
(u,z,y_1),\ (u,y_1,y_2),\ \ldots,\ (u,y_5,y_6),\ (u,y_6,z).
$$

这里还要用有向边反向出现，才推出最后一张面和两端第三点的唯一性。见 [`next_on_arm`](Lean/ThirteenStarArm.lean#L92)、[`distinct_six`](Lean/ThirteenStarComplete.lean#L62)、[`complete`](Lean/ThirteenStarComplete.lean#L84)、[`two_fans`](Lean/ThirteenStarFans.lean#L87)。两端各自的六点不同。两列之间允许共用顶点。

**例外如何处理。** [前文第四节](star-flux.md)为处理某些自由 BC 邻点，曾把模十二差式乘三。乘过以后不能除以三。若 $z$ 属于这个例外类，换过两批的角色后，$z$ 那一端一定能直接使用未乘三的差式。先沿 $z$ 那一列的五条外边传递“在 $Q$ 中为接到 $r$ 的 A”这个命题。它逐边交替，两端对 $z$ 的相对边值因此相同。于是能给 $z$ 赋一个公共值，接回 $u$ 那一列的首尾差式。见 [`relay`](Lean/ThirteenStarRelay.lean#L64)、[`calibrated`](Lean/ThirteenStarCalibrate.lean#L14)、[`enter_fixed`](Lean/ThirteenStarCalibrate.lean#L17)、[`leave_fixed`](Lean/ThirteenStarCalibrate.lean#L27) 和 [`whole_fan`](Lean/ThirteenStarFans.lean#L67)。

## 二　为什么要保留相邻三角面

六个邻点的初色 A、D 交替。记外点到本批 B 端的整数边值为 $w$。顺着五条外边，每次 $w$ 增二，按模六读。每种初色的三个邻点分别给出 $0,2,4$ 各一次。见 [`slope_step`](Lean/ThirteenStarPlaces.lean#L51)、[`arm_places`](Lean/ThirteenStarPlaces.lean#L72)。

| 固定初色 | $w\bmod 6$ | 整批共有的读数 | 用到的附加信息 |
|---|---|---|---|
| A | 2 | 第一时刻 A | 中间块固定 C |
| A | 4 | 第一时刻 D | 还看沿面次序紧跟的邻点 |
| D | 0 | 第七时刻 A | 中间块固定 B |
| D | 4 | 第七时刻 B | 还看沿面次序紧前的邻点 |

例如何以排除第二行的另一种选择？此处中间块读作接到 $r$ 的 A。若第一、第三时刻都为 A，下一邻点在第一或第三时刻必与它同色。相邻顶点同一时刻不可能同色，排除这一支后，第一时刻只能是 D。见 [`right_of_a`](Lean/ThirteenStarTime.lean#L35)、[`aa_read`](Lean/ThirteenStarTime.lean#L68) 和 [`earlier`](Lean/ThirteenStarTicks.lean#L35)。末行沿反向读相邻面，见 [`left_of_d`](Lean/ThirteenStarTime.lean#L50)、[`da_read`](Lean/ThirteenStarTime.lean#L86) 和 [`later`](Lean/ThirteenStarTicks.lean#L54)。

因此可以**先选出四个物理顶点，再任取本批的一行**。表中四个读数同时成立。四点的初色在整个大块中固定，不受其他自由位影响。见 [`band`](Lean/ThirteenStarBand.lean#L58)。

## 三　从第一时刻接到平面路径

在某一行中，初色 A 的点第一时刻仍读 A，当且仅当它在从 $p$ 出发的 AC 分量内，见 [`ac_one`](Lean/ThirteenStarAnchor.lean#L85)。第一时刻读 D 的另一点没有接到 $p$。[大块的跨组分量都能接到五圈](Lean/ThirteenIsolation.lean#L82)，而 $r,s$ 之间有 AC 边，所以这个点接到了 $s$。见 [`allCross`](Lean/ThirteenStarAnchor.lean#L43) 和 [`meets_s`](Lean/ThirteenStarAnchor.lean#L59)。

将两条 AC 路分别延长一条边，接到共同的 $u$。拼起来得到一条从 $p$ 到 $s$ 的路，除了 $u$，所有点都在 A、C 两色里。五圈上 $p,q,s,t$ 交替。任何从 $q$ 到 $t$ 的 BD 路都必须与刚才的路相交。AC 和 BD 在同一行中互斥，交点只能是 $u$。见 [`bd_walk`](Lean/ThirteenStarCut.lean#L47)、[`avoid_bridge`](Lean/ThirteenStarCut.lean#L61)、[`force_pivot`](Lean/ThirteenStarCut.lean#L84) 和 [`pivot_group`](Lean/ThirteenStarCut.lean#L96)。

这个论证包括一条 BD 路确实存在的证明。对交换批次后的另一半大块，同样的结论落在 $z$。

## 四　为什么公共第三点一定换根

控制边两侧的第三点初色一个是 A，一个是 D，见 [`common`](Lean/ThirteenStarBridge.lean#L47)。取 A 点为 $a$。固定一行 $\sigma$，只翻位 $j$ 得到 $\tau$。两行除了 $u,z$ 都同色。这里的 $\tau$ 不必等于 $\sigma$ 做完十步实际到达的那一行。

假设 $\sigma$ 中 $a$ 接 $p$。上节给出 $u$ 的另一个 A 邻点 $b$ 接 $s$。从 $s$ 到 $b$ 的 AC 路不会经过 $u$，因为它是 B。也不会经过 $z$，否则续上 $za$ 就会把 $s,p$ 连通。这条路在 $\tau$ 中仍能用，此时 $u$ 已成为 C，续上 $bu,ua$ 即到 $a$。故 $a$ 换到 $s$。原先接 $s$ 时对称。见 [`ac_extend`](Lean/ThirteenStarSwap.lean#L64) 和 [`ac_swap_roots`](Lean/ThirteenStarSwap.lean#L83)。

再任取一条旧的接根 AC 路。若它绕开原来的 C 端 $z$，在新的一行里仍可使用。公共点就会同时接到两个根。反过来也是一样。下表给出第一种情形，第二种交换 $p,s$ 和第一时刻的 A、D。

| 行 | $u,z$ | $a$ 第一时刻 | 接到 $a$ 的 AC 路必经 | 从 $q$ 到 $t$ 的 BD 路必经 |
|---|---|---|---|---|
| $\sigma$ | B、C | A | $p$ 出发，经 $z$ | $u$ |
| $\tau$ | C、B | D | $s$ 出发，经 $u$ | $z$ |

见 [`funnel_rule`](Lean/ThirteenStarFunnel.lean#L41)、[`rootSwitch_rule`](Lean/ThirteenStarFunnel.lean#L69) 和 [`forcedPair`](Lean/ThirteenStarForced.lean#L67)。同一个结论对两端的**每个初色固定为 A 的公共邻点**都成立。

## 五　还缺哪一步

上述换根利用了两行只差 $u,z$。第七时刻的 D 邻点读数在另一轮五步里，不能直接把第一时刻的推理搬过去。还需要还原倒数两步的分量和根，以及返回时其余各位可能发生的变化。[公共 D 点也换根吗？](reverse-roots.md)完成了这一步，给出两行在正反向的必经点。[两列次序与六格矛盾](fan-contradiction.md)进一步排除这条取等的控制边。

探索时曾试算局部时间记录。形式化证明从边权、邻接、时间步与路径推出结论，不读入候选记录或地图分类表。证明含有局部析取、布尔分支与整数推理，复核步骤见[研究首页](README.md)。一般四色证明仍未完成。
