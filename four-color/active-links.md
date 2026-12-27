# 同一点周围的面能否断成几片？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [表内通路](visible-paths.md) · [全行同步](all-rows.md) · [六圈](six-cycle.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

**在同一张最短面表上，只看表内实际出现的邻边，它们在每个顶点周围都沿面相连。** 由此得到更强的计数。若外侧自由 BC 分量 $J$ 的某个有向接触面在不同实现或分组中更换了搭档，那么正反抵消后，至少留下六个不同的端点和六条不同的无向实边。每份实现里，至少三个端点为 A，至少三个为 D。

沿用[最短面表](minimal-surface.md)及大块四组双色层取等条件。比较任意不同实现时还用三角形生成闭走。令 $F$ 为选定的表，$E_F(x,y)$ 表示 $xy$ 在某张面中出现，方向任意。顶点周围相连的精确结论是

$$
\mathrm{ConnectedLinks}(E_F,F).
$$

即把 $z$ 的表内邻点分成两批非空集合，必有一张含 $z$ 的面，其余两角分居两批。见 [`support_links`](Lean/ThirteenLinkageSurface.lean#L78)。结论对每个 $z$ 成立。没有假定整张原图的所有邻边都在表中。

## 一　从一个有向角传到整张面表

先只用原五圈。固定一行，取 AB 或 DC 为本层。两层均无双色圈，AB 在边界占 $p,q,r$，DC 占 $s,t$，各自连成一段。

给面标记真假，要求凡共用的边至少一端在本层，标记就一样。这个局部条件竟然足以使**全表标记恒定**。证明如下。

- 将某种标记的面单独取出，在接触本层的边上，所取部分的净量要么为零，要么等于全表净量。若一张都没取，当然为零。若取了一张，共用这条边的面就全都取了。见 [`coherent.full`](Lean/ThirteenLinkageCoherent.lean#L38)、[`coherent.hit`](Lean/ThirteenLinkageCoherent.lean#L45)。
- 如果这种标记出现过，就必定在本层某个边界点有非零净量。否则所有剩余量都在另一层的森林中，按[前篇的整数守恒](visible-paths.md)只能全为零，违反最短性。见 [`coherent.empty`](Lean/ThirteenLinkageCoherent.lean#L52)、[`coherent.starts`](Lean/ThirteenLinkageReaches.lean#L45)。
- 在这一点，流入等于流出。一条边非零，必有第二条不同的非零边。边界只有两个邻点，两边遂都被占用。这一结论沿同层边界逐点传递。若两种标记都出现，就都传到同一根，抢占同一条边，与共边标记相同矛盾。见 [`reaches.another`](Lean/ThirteenLinkageReaches.lean#L34)、[`coherent.both`](Lean/ThirteenLinkageRim.lean#L43)、[`coherent.follow`](Lean/ThirteenLinkageRim.lean#L52)、[`coherent.constant`](Lean/ThirteenLinkageConstant.lean#L34)、[`along_rim`](Lean/ThirteenLinkageSurface.lean#L52)。

## 二　从假想的断口构造标记

取含 $z$ 的那一层。假定表内邻点已经分成非空的甲乙两批，且在 $z$ 处没有跨批的角。

删去 $z$，在本层中，从甲批里每个本层邻点出发，把可达的本层点都标为甲。不同本层邻点的路径不能在删点后重新接通，否则可以绕过一条连接 $z$ 的双色边。因而每个本层邻点都保持原来的批次，见 [`unique_fork`](Lean/ThirteenLinkageFork.lean#L38) 和 [`branch.inner`](Lean/ThirteenLinkageFork.lean#L51)。

对于含 $z$ 的面，另外两角属于同一批，用这一批给面作标记。对于不含 $z$ 的面，只要有一个本层甲点就标甲，否则标乙。面内两个本层点相邻，所以若其中一点是甲，另一点也是甲。

共边若含 $z$，用另一端的批次判断。共边若含一个有别于 $z$ 的本层点，用它所在的删点分支判断。两种判断在同时适用时一致。于是得到了第一节的相容标记。见 [`mark.at_center`](Lean/ThirteenLinkageMark.lean#L44)、[`mark.off_center`](Lean/ThirteenLinkageMark.lean#L56)、[`mark.coherent`](Lean/ThirteenLinkageConnected.lean#L31)。甲乙各有表内邻边，故两种标记都有，和恒定性矛盾。见 [`active_link`](Lean/ThirteenLinkageConnected.lean#L45)。

## 三　内外交接为什么一定留下一条非零边

仍按[全行同步](all-rows.md)记 $C(a,b)$ 为从 $J$ 中各点看出去的有向对边总净量。若有 $b$ 使 $C(a,b)\ne0$，称 $a$ 是余边端点。若 $a$ 在 $J$ 外，表中既有它接向 $J$ 的邻边，也有它接向另一个 BC 点的邻边，称它是表内交接点。见 [`liveGate`](Lean/ThirteenVisibleLive.lean#L52)、[`tableGate`](Lean/ThirteenVisibleLive.lean#L55)。

固定表内交接点 $a$。把它的邻点 $y$ 分成两类，甲类满足下面至少一项。

- $y\in J$。
- 表中有以 $a,y$ 为两个角、第三角在 $J$ 内的面。

已知的内侧邻点属于甲，外侧 BC 邻点属于乙，因为一个 BC 点只要与 $J$ 中一点相邻就会在同一个分量里。第二节给出跨类角。若甲端本身在 $J$ 中，乙端按第二项也在甲类。故甲端 $y$ 在 $J$ 外，且边 $ay$ 既有一张第三点在 $J$ 内的面，也有一张第三点在外的面。由[逐面单位和同向第三点唯一](unit-faces.md)，两面取向相反，只有前一面在 $C$ 中计数。见 [`charged`](Lean/ThirteenVisibleTransition.lean#L40)、[`transition`](Lean/ThirteenVisibleTransition.lean#L58)、[`tableGate.active`](Lean/ThirteenVisibleLive.lean#L59)。

把前篇的交接点放进来。若外侧邻边用到临时边 $ps$，就在原表用 $pq$ 代替，这里要求的是表内外侧 BC 邻点。将两行先对齐到同色关系相同，再将第三点的结论带回旧行。见 [`table_outer`](Lean/ThirteenVisibleTable.lean#L52)、[`splice.on_table`](Lean/ThirteenVisibleTable.lean#L72)、[`jump.normalize`](Lean/ThirteenVisibleThird.lean#L57)、[`jump.traced`](Lean/ThirteenVisibleThird.lean#L73)。

## 四　为什么至少三处加三处

一张面如果改配，它和旧搭档对应的两条边都有非零净量。丢失外部联系的两个端点，加上上节给出的第三点，共有三个不同的同色余边端点。哪一行都可以选作旧行，见 [`moves.active_three`](Lean/ThirteenVisibleActive.lean#L77)。

每个端点都至少有两条不同余边。如果三个同色点合计只有两个对端 $d,e$，三点就都接到 $d,e$，还都从分量外接到 $J$。在 $J$ 内取接通三处的路径，允许交叠，把它们收成一个点。连同 $d,e$，就得到 $K_{3,3}$ 子式，违背平面性。见 [`no_triple`](Lean/ThirteenVisibleHub.lean#L57)、[`liveGate.spread`](Lean/ThirteenVisibleSpread.lean#L59)。故对端也有三个，颜色与原来的三点相反。

[`activeThree.six`](Lean/ThirteenVisibleSix.lean#L68) 得到两批各三点。[`activeSix.vertices`](Lean/ThirteenVisibleEdges.lean#L52) 和 [`activeSix.edges`](Lean/ThirteenVisibleEdges.lean#L64) 分别抽出六个不同端点和六条互不重复的实边。记录后一组时统一从 A 写到 D，每条边净量可以为正也可以为负，反向不会再计一次。于是只要能用五个点覆盖全部余边端点，配对就必固定，见 [`five_fixed`](Lean/ThirteenVisibleResult.lean#L63)。三块反设下见 [`three_active`](Lean/ThirteenVisibleResult.lean#L83)。

这里的六条边按正反抵消后仍有非零净量的物理位置计数。前面十二项问题的长度按出现次数计数，二者不能直接代换。[下一篇](six-cycle.md)研究六条恰好够用的情形。本篇不使用图构形分类。一般四色证明未完成。
