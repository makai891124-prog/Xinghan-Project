# 表外的根路径，能在同一张最短面表里重走吗？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [三点控制](small-control.md) · [邻点连接的早期版本](active-links.md) · [着色与十时刻](table-core.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

**可以。** 取平面五圈，轮心记为 $v$。在删心图 $G-v$ 上，固定一张具有指定有向五边界的最短三角面表 $S$。最短指所有同边界、每个三角形的三条边都真实存在的表中，按出现次数计的面数最少。以下结论同时适用于这张表上的所有顶点和路径。

只要起点和终点在表中出现，对中途允许访问的顶点给出**任意**条件 $J$，就有

$$
a\overset{J}{\longleftrightarrow} b \text{ 在 }G-v
\quad\Longleftrightarrow\quad
a\overset{J}{\longleftrightarrow} b \text{ 只走表内边}.
$$

正式陈述见 [`walk_iff`](Lean/ThirteenLiftWalkVisible.lean#L29)。对任意两份条件，只要它们对所有表内点的判断相同，上式真值就相同，见 [`depends_on_seen`](Lean/ThirteenLiftWalkVisible.lean#L42)。五个外圈点可以作为根。这里保留可达性，路径长度、经过的表外点、最短路的条数均没有被要求保持。

本篇不用三块分组、双色树、颜色记录或三角形生成闭走。所用的平面性是[每个子式都没有五点完全图和三对三完全二部图](Lean/Reduction.lean#L67)。没有从图外预先指定“哪一边是里面”。

## 一　从一段邻点开始，不能预设它绕满一圈

称表中出现的点为可见点。固定可见点 $z$。若 $z,i$ 同在表中一张面上，称 $i$ 为它的表内邻点。将面 $(z,i,j)$ 读成 $i$ 到 $j$ 的有向边，得到 $z$ 的邻点表。先只取其中一个连通部分 $N$。在相邻面间传播时，每一步都以同一个 $z$ 为中心，见 [`linked`](Lean/ThirteenBoundaryCoreLinked.lean#L29)、[`linked.patch`](Lean/ThirteenBoundaryCoreLinked.lean#L46)。

先考虑 $N$ 不含任何与 $z$ 共外圈边的点的情形。对 $N$ 的任意子集 $K$，邻点表从 $K$ 流出的正向次数减反向次数为零。因为每条非外圈轮辐正反相消，剩余的边界只会在外圈轮辐上出现。见 [`gate_sum`](Lean/ThirteenBoundaryCorePatch.lean#L37) 和 [`Patch.zero`](Lean/ThirteenBoundaryCorePatch.lean#L45)。

因此 $N$ 至少有三个点。沿其中一张面的一条轮辐翻到对面，第三点一定不同，且仍属于 $N$。再删去 $N$ 中任意一点 $d$，其余点仍相连。若删点后分开，取某一段可达集 $K$。它和另一段都只能通过 $d$ 与外界接触。轮辐 $zd$ 在[最短表中至多有两个可见第三点](Lean/ThirteenCoreTwo.lean#L34)，两段各占一个。于是 $K$ 的总流出只剩一条非零净边，与零流出冲突。见 [`third_point`](Lean/ThirteenBoundaryCoreEnter.lean#L29) 和 [`around_neighbor`](Lean/ThirteenBoundaryCoreAround.lean#L29)。

## 二　从任一远点取得三个不同入口

取可见点 $a\notin N\cup\{z\}$。先指定 $N$ 中任意两个点 $i,j$。在原图 $G$ 中避开 $z,i,j$，从 $a$ 和任一剩余邻点仍能各自到达轮心。

- 若 $ij$ 是边，删掉的三点成团。若另有一侧包含可见点却到不了轮心，把那一侧投到团上可以缩短面表。用到的是[最短性与团分离](Lean/ThirteenCoreHub.lean#L41)。
- 若 $ij$ 没有边，三点之间只剩经过 $z$ 的边，构成森林。取所有不到轮心的剩余点所碰到的面。这批面的净边界只能落在这片森林上，森林无法承载非零整数环流。于是它们可以整批删去，仍与最短性冲突。

形式步骤见 [`forest_if_missing`](Lean/ThirteenBoundaryCoreForest.lean#L48) 和 [`hub_after_three`](Lean/ThirteenBoundaryCoreHub.lean#L29)。轮心只在这里用来接通剩余外圈，最后的根路径替换仍在删心图中进行。

连接这两段，从 $a$ 走到首次遇见 $N$ 的位置，得到一个不同于 $i,j$ 的入口。再次指定已经得到的入口，就能取出三个不同入口。三条路在进入 $N$ 之前都避开 $z$，可以反复合并，见 [`enter`](Lean/ThirteenBoundaryCoreEnter.lean#L46)、[`another_arm`](Lean/ThirteenBoundaryCoreArms.lean#L29)、[`arms_three`](Lean/ThirteenBoundaryCoreArms.lean#L42)。

## 三　为什么不能从背面直接到中心

若从 $a$ 还可以不碰 $N$ 就到 $z$，在第一次抵达 $z$ 前停下。现在四条路从 $a$ 分别接到三个入口和 $z$。只收缩它们进入这四个终点前的连通部分，合并处按同一顶点处理，见 [`four_arms`](Lean/ThirteenBoundaryCoreFold.lean#L29)。

收缩后，$a,z$ 相邻，且三个入口都是二者的共同邻点。第一节保证每两个入口之间都能避开第三个入口而相通，路径全在 $N$ 内，因而避开收缩部分与中心。这正是[三路禁子式引理](Lean/ThirteenCrossThree.lean)排除的情况。见 [`no_back_door`](Lean/ThirteenBoundaryCoreDoor.lean#L29)。

特别地，若 $z$ 另有一个不属于 $N$ 的表内邻点，它和 $z$ 的那条边本身就造成矛盾。

## 四　外圈上会不会有两段例外

若 $z$ 在外圈，恰有两条外圈轮辐。它们若落在不同的连通部分，一部分在邻点表中没有边通向另一部分，净流出为零。但是两条外圈轮辐只有一条被这一部分计入，净量绝对值应为一，见 [`outer_two`](Lean/ThirteenBoundaryCoreRim.lean#L29) 和 [`separated_flow`](Lean/ThirteenBoundaryCoreRim.lean#L36)。

所以只要邻点表有多段，其中一定能取到一段不碰外圈边。第三节已经排除。由 [`intrinsic_links`](Lean/ThirteenBoundaryCoreIntrinsic.lean#L42)，所有表内邻点沿面相连。这一步把[较早的邻点连接结论](active-links.md)从双色树取等的场合推广到任意所述最短表。

## 五　把路径交还给观测者

若一段路只有端点可见，且其中一点不在外圈，以该点为中心。另一端若不在它的邻点表中，这段路就违反第三节。见 [`shortcut`](Lean/ThirteenBoundaryCoreShortcut.lean#L29)。

两端都在外圈时，只需另看隔一席的情形。把五席旋转成 $p,q,r,s,t$，设端点为 $q,t$。若它们没有在同一张面上出现，沿 $t$ 的邻点表可从 $p$ 到 $s$，避开 $t,q$。这条路只含可见点，和假定的表外路不相交。两条路在外圈端点交错，违反[五圈不交叉定理](Lean/Cross.lean#L197)。见 [`across_two`](Lean/ThirteenLiftWalkAcross.lean#L41)、[`rim_pair`](Lean/ThirteenLiftWalkSeats.lean#L52)。

这样得到 [`hidden_shortcut`](Lean/ThirteenLiftWalkAll.lean#L29)。直接取一条原图边，还得到 [`all_edges`](Lean/ThirteenLiftWalkAll.lean#L45)。两个可见点之间的每一条真实边都在表中。

沿任意走法，保留上一个可见点，遇到下一个可见点时按上述结论接一条表内边。若这两个点相同可以原地不动。对走法长度作归纳，得到 [`trim_to_table`](Lean/ThirteenBoundaryCoreProject.lean#L29) 和 [`visible_iff`](Lean/ThirteenLiftWalkVisible.lean#L35)。缩短一条路时没有制造新顶点，自然不会改变留下的点在给定时刻的颜色。

下一步是允许时刻之间的连通块也变化，见[着色延拓与十时刻记录](table-core.md)。本篇的“连通”只说最短表和可见点。表外点能不能直接丢掉，还需要检查它们的着色如何接回。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
