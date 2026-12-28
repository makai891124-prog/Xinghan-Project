# 从一般四色反设到同一张面表上的五个起读位置

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [补弦与子式](chord-minors.md) · [可见分组](visible-masks.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

**[`four_iff_exit`](Lean/ThirteenCompletionResult.lean#L55) 已在 Lean 4 中证明一个等价归约。一般四色目标仍未证明。** 这里的一般目标是[本工程的 FourColor](Lean/Bridge.lean#L148)，量化任意顶点类型和任意有限支撑的禁子式平面图。

新的 [`exit_problem`](Lean/ThirteenCompletionResult.lean#L52) 只问满足 [`scene`](Lean/ThirteenCompletionScene.lean#L45) 的五轮能否双重复用。场景中已经有最短的真实三角面表、五种起读位置、每种位置至少三种在真实内点上有别的分组。这些附加条件现已从一般反设推出。场景本身没有写入“图不可着色”或“没有双重复用”。

## 一　不预设三角剖分

假设存在一个平面反例。[`complete`](Lean/ThirteenCompletionTake.lean#L41) 用两个非负整数按字典序下降。

$$
\bigl(n,\ 6n-\operatorname{degreeSum}(G)\bigr).
$$

1. 如果有支撑点更少的不可四色子式，就换成它。平面性传给子式，第一项下降。
2. 否则得到临界图。它删去至多两点后仍连通，支撑内每点至少五邻。若有一个长度大于三的非分离无弦圈，[`diagonal`](Lean/ThirteenInsertResult.lean#L29) 给出圈上两个不同且不相邻的点。由[补弦定理](chord-minors.md)补边后仍然平面，原有边全部保留，所以仍不可四色。[`plus_two`](Lean/ThirteenCompletionDegrees.lean#L59) 保证度数和恰好增加二，原图的度数和小于 $6n$，第二项严格下降。
3. 不能再走这两步时就得到临界图，且所有非分离无弦圈都是三角形。每次补边后都重新判断临界性和圈的条件。

因此不需要假设最初的反例就有面表。新图可能换过子式也可能补过边，**不能**把新图上的着色记录直接当成最初图的记录。后续所有比较都固定在最终这同一张图上。

## 二　同一张表上有哪几种读法

用[五轮构造](wheel-table.md)选中心 $v$、五个邻点的次序 $Y$ 及最短面表 $T$。[`every_hub`](Lean/ThirteenCompletionScene.lean#L70) 还表明上述临界图的每个度五中心都能这样做。

令 $l$ 是原支撑去掉 $v$。[`real_list`](Lean/ThirteenCompletionReal.lean#L45) 证明 $l$ 正好列出全部可见顶点。每条删中心图的实边都出现于 $T$，出现于 $T$ 的边都是真的。若 $l$ 有 $k$ 个点，表中三角形出现次数为 $2k-7$。邻点按相邻面相连，三角形生成性质也成立。

五种起读位置只循环移动有向边界的第一项，[`same_min`](Lean/ThirteenCompletionRotate.lean#L71) 保证表 $T$ 和它的最短性同时保留。每一种读法都可以找到一份合法着色，让起点和隔一个位置的点同色。[五轮的无弦性质](Lean/Chordless.lean#L136)在这里给出了所需的着色见证。然后统一为 [`tones`](Lean/ThirteenCompletionColor.lean#L43) 的命名。

| 位置 | 第一 | 第二 | 第三 | 第四 | 第五 |
|---|---|---|---|---|---|
| 角色 | A | B | A | C | D |
| 二位编码 | 00 | 10 | 00 | 11 | 01 |

第一位区分 AD 和 BC。[`initial`](Lean/ThirteenCompletionColor.lean#L67) 使用全局颜色重命名，不允许在不同顶点各自改写角色。不同起读位置可以选不同的初始着色。

## 三　“至少三种”的量词

固定任一起读位置，再任取一份符合上表的合法着色 $\alpha$。在没有双重复用的反设中，两块定理推出另有 $\beta,\gamma$，它们在五圈和支撑 $l$ 之外与 $\alpha$ 一致。三份第一位分组两两不同。见 [`two_more`](Lean/ThirteenCompletionReads.lean#L60)。

[`real_difference`](Lean/ThirteenCompletionReal.lean#L60) 和 [`triple`](Lean/ThirteenCompletionReads.lean#L45) 将这种差别落到实点。对每一对着色，都能在 $T$ 中找到一个五圈以外的点，第一位不同。三对不必在同一点有差别。只要三种二值分组两两不同，事实上就不能全靠一个二值位置来区分。

[`all_starts`](Lean/ThirteenCompletionReads.lean#L76) 对五个位置同时给出上述性质。它的量词是

$$
\forall o\ \forall\alpha\text{ 合法且符合该位置编码}\quad
\exists\beta,\gamma\text{ 满足同边界及三对差异}.
$$

这还不保证 $\alpha,\beta,\gamma$ 覆盖所有分组。需要覆盖时应额外证明 [Trio.covers](Lean/ThirteenTrio.lean)，也不能把不同起读位置的见证擅自拼成同一条时间轨道。

## 四　两个方向怎样接上

若一般四色目标成立，场景自带平面性和有限支撑，故整图可着色。由[度五双重复用等价](Lean/Bridge.lean)，存在出口。

反过来，若一般目标失败，[`reduce`](Lean/ThirteenCompletionResult.lean#L45) 在同一顶点类型上构造一个支撑不增的临界图，在其中给出场景并证明没有出口。这与“每个场景有出口”矛盾。两方向合起来才是 [`four_iff_exit`](Lean/ThirteenCompletionResult.lean#L55)。

现在待证的是每个场景都有出口。用[十二项排除](twelve-defect.md)时仍要给出它自己的冻结、回返、分量和长度条件。几何入口的补齐并未自动产生那些时序条件。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)

[继续用同一张面表比较五席](three-seats.md)，可以把条件加强到连续三个物理位置各有四种分组，仍得到一般四色与加强后的出口命题等价。
