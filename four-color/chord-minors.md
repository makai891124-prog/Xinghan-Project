# 怎样从禁子式定义证明补弦仍然平面

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [两行检验](integer-tests.md) · [五轮出口归约](real-reduction.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

假设图有有限支撑，支撑内每点至少三个邻点，删去至多两点后余部仍相通。这里平面性只要求图的任何子式都不含 $K_5$ 或 $K_{3,3}$。

**[`planar_chord`](Lean/ThirteenObstructionResult.lean#L45)　在这样的平面图上，指定任一非分离无弦圈，给圈上两个不同且不相邻的点补一条边，所得图仍是平面图。** 这是一次补一条弦的命题。补过之后若要再次使用，需要在新图里重新检查圈的条件。

我们先对[整数检验表](integer-tests.md)做补弦，再证明有这张表足以排除两个禁子式。后半段对任意有限支撑图成立，无需连通性。

## 一　沿弦拆一行

把圈从 $x$ 起读，在 $y$ 切开为 $A:x\to y$ 和 $B:y\to x$。替换成两行

$$
r_1(W)=W(y,x)+\sum_A W,\qquad r_2(W)=W(x,y)+\sum_B W.
$$

对旧边，两弧没有共同的无向实边，绝对净次数和不变。新边的两个方向由两行各占一次。见 [`one_side`](Lean/ThirteenInsertSplit.lean#L29)、[`compare_old`](Lean/ThirteenInsertSplit.lean#L43)、[`new_edge_load`](Lean/ThirteenInsertSplit.lean#L52)。

若读数在旧图上就不能积分，两条新行之和等于被替换的那一行。旧行若非零，两条新行至少一条非零。若旧图能积分而新图不能积分，任取旧图的势 $\psi$，必有 $W(x,y)\ne\psi(y)-\psi(x)$。两行恰好读出相反的非零误差。见 [`marked_new`](Lean/ThirteenInsertSignal.lean#L43)、[`keep`](Lean/ThirteenInsertKeep.lean#L35)、[`chord_atlas`](Lean/ThirteenInsertResult.lean#L46)。

## 二　删边时只需合并一对

现在只知道有一张满足三条要求的线性检验表。设要删的边为 $xy$，记单位读数为 $I=U_{xy}$。

- 若 $I$ 可积分，每行都在它上面取零。删边后其余读数足够决定所有行，直接保留。
- 若 $I$ 不可积分，至少两行非零，同时 $\sum_r|r(I)|\le2$。所以恰有两行 $f,g$，各取 $1$ 或 $-1$。见 [`pair_of_bad`](Lean/ThirteenOmitTwo.lean#L37)。

选择 $\varepsilon=\pm1$ 使 $h=g+\varepsilon f$ 在 $I$ 上为零，以 $h$ 代替这两行。三角不等式保证各边费用不增加。关键还要检查，**新图里的故障能否只被一行检出**。

对删边后不可积分的 $W$，在原边上调一个整数 $n$ 使 $f(W+nI)=0$。可以这样选，因为 $|f(I)|=1$。原图中的 $W+nI$ 仍不可积分，否则限制回去就是新图的一份势。原表至少两行报出非零，且其中不包括 $f$。此时

$$
g(W+nI)=h(W+nI)=h(W).
$$

其他行在 $I$ 上为零，读数也不变。因此两份见证都留了下来。见 [`independent`](Lean/ThirteenOmitAdjust.lean#L56)、[`switch_off`](Lean/ThirteenOmitSign.lean#L66)、[`join_rows`](Lean/ThirteenOmitJoin.lean#L32)。逐边删除得到 [`inherited`](Lean/ThirteenOmitResult.lean#L32)。

## 三　收缩时怎样防止费用翻倍

要把 $x$ 收入 $y$。若 $x,y$ 有公共邻点 $z$，先删去 $xz$，保留 $yz$。这一步对所有公共邻点同时做。被收缩的边 $xy$ 保留，收缩后的邻接和直接收缩相同，每条像边只有一条对应的原边。见 [`prune_covers`](Lean/ThirteenTransferPrune.lean#L56)、[`prune_single`](Lean/ThirteenTransferSingle.lean#L59)。

将收缩图上的 $W$ 沿顶点映射拉回。$xy$ 读零，所以原图的势在 $x,y$ 上相同，能下降为像图的势。故像图上不可积分的读数在原图也不可积分。每条像边的单位读数恰拉回一个单位读数，仍有两单位上界。见 [`descends`](Lean/ThirteenTransferPull.lean#L61)、[`pull_unit`](Lean/ThirteenTransferUnit.lean#L34)、[`contract_simple`](Lean/ThirteenTransferUnit.lean#L50)。[`descend`](Lean/ThirteenTransferResult.lean#L45) 将两条计数约束传给任意子式。

## 四　两次数同一张表

记支撑点数 $n$，无向边数 $m$。Lean 用度数和 $2m$ 以避免除法。先去掉在所有单位读数上都为零的行。有限支撑保证这些行对全部反对称读数都为零，见 [`restrict_zero`](Lean/ThirteenRankTrace.lean#L35)、[`inactive`](Lean/ThirteenRankClean.lean#L35)、[`clean`](Lean/ThirteenRankClean.lean#L54)。令 $F$ 为清理后的行数。

**行数下界**　只要 $m>n-1$，就有某条边的单位读数不可积分，否则一切反对称读数都可积分，违反[森林边数界](Lean/ThirteenCrossTree.lean#L35)。删这条边合并两行，边数和行数各减一。合并后即使产生零行也保留。最后一次合并至少留下一行，故 [`rows_lower`](Lean/ThirteenRankLower.lean#L57) 给出

$$
m-n+2\le F.
$$

**行数上界**　看单独一行 $f$，只留下 $f(U_{xy})\ne0$ 的边。任何接触这些边的点至少接触两条，否则给该点单独赋势就能把唯一的那条单位读数写成势差，与 $f$ 的取值矛盾。见 [`another`](Lean/ThirteenRankPoint.lean#L35)。于是这一行至少接触三个点。若图没有三角形，从一条边的两端各找另一个邻点，所得两点必不同，故至少接触四点。每点的绝对费用至少二。见 [`cost_min`](Lean/ThirteenRankCost.lean#L41)。

交换求和次序，每条无向边按两个方向算，每个方向合计至多二。因此一般情形有 $6F\le4m$，无三角形时有 $8F\le4m$。这就是 [`row_limits`](Lean/ThirteenRankCap.lean#L56)。

合并两界，加上 $m\le n-1$ 的稀疏情形，[`edge_bounds`](Lean/ThirteenRankResult.lean#L35) 对 $n\ge3$ 给出

| 条件 | 推出 | 被排除的图 |
|---|---|---|
| 一般 | $m\le3n-6$ | $K_5$ 有十条边而上界为九 |
| 无三角形 | $m\le2n-4$ | $K_{3,3}$ 有九条边而上界为八 |

检验 $K_{3,3}$ 时先删掉同岸可能多出的边，再使用第二行。见 [`no_five`](Lean/ThirteenObstructionFive.lean#L50) 和 [`no_six`](Lean/ThirteenObstructionSix.lean#L53)。因为子式也有表，[`planar_of_atlas`](Lean/ThirteenObstructionResult.lean#L36) 得到禁子式意义下的平面性。在本篇开头的连通与度数条件下，[`plane_iff`](Lean/ThirteenObstructionResult.lean#L41) 进一步给出平面性与存在整数检验表的等价。

这里两种计数从相反方向夹住同一份数据。补弦、删边和收缩所保留的是整数检验的性质，未假定操作后每一行还能画成简单圈。下一步是用补弦把[临界图变成有五轮和面表的反例候选](real-reduction.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
