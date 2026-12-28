# 允许一张面暂时没有读数

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [标价场主文](frame-fields.md) · [绕数](winding-field.md) · [走到边上](edge-directions.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

如果暂时允许三角面上写 $0$，内部平衡的方程依旧有意义。这个零表示**这张面尚未在这一层取正负号**。它和五圈某一点周围相加得零，承担着两件不同的事。

## 一　从两份完整记录拆出两簇

在同一张面表上取两份合格的记录 $\sigma,\tau$。逐面比较，把相同处的 $\sigma$ 收进 $A$，把相反处的 $\sigma$ 收进 $B$，各自其余位置留空。于是

$$
\sigma=A+B,\qquad \tau=A-B .
$$

这两式在整数上成立。模三中二有逆元，所以 $A,B$ 在每个内点仍分别平衡。即使两簇的面在一个点周围穿插出现也成立。见 [`split`](Lean/FourteenPiecesCut.lean#L68)。反方向，只要两簇分别平衡且支撑恰好互补，任取两边的签名就能合成一份完整记录，见 [`fill`](Lean/FourteenPiecesAdd.lean#L72)。

沿五个位置取定一个起点。项目的场景提供各个位置的单零记录，整体反号能用来统一朝向。取第一席和第三席两份，得到下面的读数，表中 $-$ 表示 $-1$。

| 五圈读数 | 0 | 1 | 2 | 3 | 4 | 净绕数 |
| --- | --- | --- | --- | --- | --- | --- |
| $\sigma$ | 0 | − | + | + | − | 0 |
| $\tau$ | + | − | 0 | − | + | 0 |
| $A$ | − | − | − | 0 | 0 | −1 |
| $B$ | + | 0 | − | + | − | 0 |

见 [`get_wave`](Lean/FourteenPiecesTone.lean#L55)、[`start`](Lean/FourteenPiecesStart.lean#L68)、[`first_partial`](Lean/FourteenPiecesStart.lean#L56) 和 [`second_partial`](Lean/FourteenPiecesStart.lean#L63)。

这里已经得到相邻两零和非零绕数，**代价是 $A$ 留有空面**。两种直接补法都让非零绕数消失。若把“局部读数已有想要的性质”直接推成“完整实现也有”，就漏掉了本题核心的一步。

## 二　有多少种补法需要关注

在 $B$ 原来占用的面上重新选取正负号，保持内部平衡，叫作 $B'$。以下是一条充分条件。

> 只要 $B'$ 的五圈读数既不同于 $B$，又不同于整体反号的 $B$，那么 $A+B'$ 和 $A-B'$ 中至少一个有相邻两零。

尤其只要有一席的零与非零发生改变，就够了。见 [`retry`](Lean/FourteenPiecesResult.lean#L48) 和 [`zero_changed`](Lean/FourteenPiecesResult.lean#L76)。无需预先挑对符号。用上表的基点，旧两角 $A+B,A-B$ 已知没有相邻两零，另两角确实来自同一张表，因而可以合法调用[四角关系](field-clusters.md)。

## 三　任意互补两簇上的限制

更一般地，假设整张图没有出口。固定一簇 $B$ 的实现，只要求它在外圈至少一个位置的和非零。把另一簇任意两种允许的内部实现写成 $A,A'$，四个完整实现

$$
 A+B,\quad A-B,\quad A'+B,\quad A'-B
$$

形成同一个加法方格。第一条边在边界有变化。如果第二条边也有变化，四角关系迫使两条对角线都互为反号。这使 $A'$ 的边界必为 $-A$ 的边界。见 [`square_add`](Lean/FourteenPiecesLock.lean#L40)、[`rigid_piece`](Lean/FourteenPiecesLock.lean#L68)。

这限制的是**边界能看出的差异**。无法据此断定每个内点只有唯一实现，或断定两块互换支撑后仍受同一种限制。现在把这些符号放到[实际共用的边](edge-directions.md)上，可以得到一条空间中的必要条件。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
