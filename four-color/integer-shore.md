# 两端的面可以重复，邻边的净次数为什么必须反号？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [跨组边](cross-forest.md) · [两列配对](strip-order.md) · [Lean 入口](Lean/Study.lean) · [声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv)

在控制分量只含一条边 $uz$ 的分支里，上一份证明需要给出两列共首尾的外邻点。**现在只要在一端给出一条外邻边，它的正反出现次数不相等，就能构造所需的两列。** 若边上一点的初色在大块中固定，还能把两个时刻的传递和整数净次数联系起来。

记 $\Phi_u(a,d)$ 为面表中以 $u,a,d$ 为正向循环顺序的出现次数减去反向次数，其中 $a,d$ 都在控制边外。设此值为非零整数 $n$，$a,d$ 的初色固定为 A、D。

**那么另一端有一条实际邻边 $be$，初色依次为 A、D，且**

$$
\Phi_z(b,e)=-\Phi_u(a,d)=-n.
$$

这一对 $b,e$ 可以在取时间记录以前选定。第一帧与第七帧的传递都能用这一对。这是 [`Sole.flux_transfer`](Lean/ThirteenStreamTransfer.lean#L81)。它对任意有重数、有正反抵消的有向面表成立，条件见第四节。

## 一　为什么先看净次数

把每个含 $u$ 的面循环写成 $(u,i,j)$，沿外边记 $i\to j$。得到的有向边表为 [`linkTable`](Lean/ThirteenStreamTable.lean#L33)。再去掉触及 $z$ 的边，得到 [`shore`](Lean/ThirteenStreamTable.lean#L38)，记为 $E$。交换 $u,z$ 得表 $D$。这里的 $D$ 是表名，色名 D 另由上下文标明。

对任意有向边表，在某对端点 $i,j$ 上将出现次数相减，得到 [`flow`](Lean/ThirteenStreamBook.lean#L55)。若 $W$ 是反对称整数权，把这对端点的全部出现同时取走，原总和减少的量恰好是 $\Phi(i,j)W(i,j)$。因此若总和为正，必定有一对物理端点，按某个方向读时，净次数与权值同时为正。见 [`drop_pair`](Lean/ThirteenStreamRemove.lean#L27)、[`nonpos`](Lean/ThirteenStreamPositive.lean#L22) 与 [`pick`](Lean/ThirteenStreamPositive.lean#L58)。

给一组顶点 $S$，以 $[i\in S]-[j\in S]$ 作边权，得到从 $S$ 流出的净次数。若只有一条跨过切口的边具有非零净次数，就可以从这个和中读出它的值，见 [`out_single`](Lean/ThirteenStreamCut.lean#L53)。

## 二　从面表得到两条守恒律

$u,z$ 都不在五圈边界上。对完整的邻边表，两种取向的轮辐按面抵消，故任一切口的总和都是零。拿走经过另一端的边后，只剩共同面的第三点所带来的差额。

| 在哪张表上算 | 哪些切口守恒 |
|---|---|
| 仅 $E$，或仅 $D$ | 集合中不含 $u,z$ 的公共邻点 |
| 两表相加 | 所有集合 |

因为同一面 $(u,z,a)$ 在一端拿掉的是 $z\to a$，另一端拿掉的是 $a\to u$。将两个中心都视为在切口外，这两项反号。见 [`at_zero`](Lean/ThirteenStreamZero.lean#L46)、[`tip_cancel`](Lean/ThirteenStreamOpposite.lean#L35)、[`shore_single`](Lean/ThirteenStreamOpposite.lean#L59) 和 [`shore_cancel`](Lean/ThirteenStreamOpposite.lean#L54)。这里没有给同一物理顶点的不同出现分别指定独立读数。



## 三　一条净次数非零的邻边怎样找到另一端

固定一行单翻，沿用[两组互不相交的配对层](strip-order.md)。假设 $a$ 配到 $b$，从 $a$ 出发的边 $ac$ 净次数非零。删去两个中心和 $a$ 所在的整个配对分量，取 $c$ 所在的连通区域 $K$。

1. 第一张表里跨过 $K$ 边界的非零边，外端只能是 $a$。在这个区域内能接到 $a$ 的另一端又只能是 $c$。这里用到平面分离和配对唯一性，允许两侧物理点重合。见 [`alone`](Lean/ThirteenStreamAlone.lean#L25)、[`Traffic.entry`](Lean/ThirteenStreamChannel.lean#L38)、[`Traffic.exact_entry`](Lean/ThirteenStreamChannel.lean#L47)。
2. 这个切口的流出量是 $\Phi_u(c,a)\ne0$。两表之和为零，另一张表必须有边跨过同一切口。同样的论证把它定到 $d,b$。于是 $c$ 配到 $d$，且 $\Phi_z(b,d)=-\Phi_u(a,c)$。见 [`Traffic.carry`](Lean/ThirteenStreamCarry.lean#L22)。
3. 如果只有非零边 $ac$，尚未给出 $b$，从 $c$ 沿非零边走，避开 $a$，必能碰到公共邻点。否则把这样能到达的全部点放在一起，单表守恒要求它们流出量为零，实际却只有 $\Phi_u(c,a)$。交换 $a,c$ 同理。两边可达区域不能重叠。见 [`Traffic.anchor`](Lean/ThirteenStreamAnchor.lean#L44)、[`Traffic.disjoint`](Lean/ThirteenStreamLine.lean#L34)。
4. 选出这两个公共邻点之间的一条简单路。任何这样的缩短都保留 $a,c$。从一个公共邻点用第二步逐边走到另一个，得到两列，见 [`Traffic.line`](Lean/ThirteenStreamLine.lean#L40)、[`Traffic.both_lines`](Lean/ThirteenStreamLift.lean#L59)。初色在全部大块实现中固定的性质，沿相邻的 A、D 点传到整列，再从公共点传到另一列。见 [`Sole.held_strip`](Lean/ThirteenStreamFixed.lean#L75)、[`Sole.stable_line`](Lean/ThirteenStreamTransfer.lean#L67)。

## 四　时间见证与结论的范围

输入为同一五圈上的三批回返资料、单边控制条件、两种根缺失、跨组边达到等式、有向三角面表和三角形生成闭走条件。具体类型见 [`Sole.count_iff`](Lean/ThirteenStreamResult.lean#L61)。推理使用实际物理邻接，配对层中为分离而加的辅助边不计入任何面表。

设 $H_u(r,s,n)$ 表示在 $u$ 这端能找到一条固定初色 A、D 的有序邻边，净次数为 $n$，两次分别满足下表的同读要求。

| 条件 | 读数为 $+$ | 读数为 $-$ | 与谁同读 |
|---|---|---|---|
| [`firstHit`](Lean/ThirteenStreamHits.lean#L50) | A | D | 第一帧，A 初色端与 $z$ |
| [`lastHit`](Lean/ThirteenStreamHits.lean#L54) | A | B | 第七帧，D 初色端与 $z$ |

同读在每一行内比较。表的上下两行可以用两份不同的初始实现。见 [`hitCount`](Lean/ThirteenStreamResult.lean#L47)。用 $\bar r$ 表示变号，在 $n\ne0$ 时有

$$
H_u(r,s,n)\quad\Longleftrightarrow\quad H_z(\bar r,\bar s,-n).
$$

这里比较的是每个净次数值能否出现。并没有把所有可能的见证行逐个数一遍，也没有假定完成一次回返后行号固定。

[单边控制的后续证明](single-edge.md)已将这个等式与每端的内部整数环绕对照，从而排除单边控制。一般三块 BC 分支和一般四色证明仍然开放。

证明使用有限表的求和、切口、图上的路和实际的五步转移，不调用平面图分类表。进入 `four-color/Lean` 运行 `python -B verify.py --replay` 可复核。
