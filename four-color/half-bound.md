# 从一条轨迹的禁返到一整类读数的上界

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [交界处保留了什么](two-gates.md) · [原来按一个点分组](two-samples.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

设整盘无出口。它的含义是删去中心以后，没有任何合法着色能让五个邻点只用三色。只在一条轨迹里没走出，不能代替这个假设。这里沿用[五位读数](five-phases.md)，取能实现的一组，令 $N$ 为其中的实现数。

## 为什么能数全体

记规范走 $k$ 步为 $F_k$。对目的层的任意条件 $E$，把它拉回出发层，核对

$$
\#\{f:E(F_k f)\}=\#\{g:E(g)\}.
$$

证明先按一个方向数，逐步利用交换两次复原的换色函数，把满足条件的出发样本送过去。再向补集做同一件事，两边总数相同，就逼出等号。见 [`send`](Lean/FourteenReturnMassCount.lean#L51)、[`many`](Lean/FourteenReturnMassCount.lean#L69) 和 [`pullback`](Lean/FourteenReturnMassResult.lean#L70)。特别地，每个目的层实现都有原像，见 [`onto`](Lean/FourteenGateMarkCover.lean#L64)。这里没有假设一条轨道遍历了整组。

## 十步以后的去处

取一批实现 $S$。若其中任意两份都至少共用一种交界读数，$F_{10}$ 会把它们全部送到 $S$ 之外。否则有一份实现十步复原了某一端，违反[交界处的禁返](two-gates.md)。原像计数于是给出

$$
|S|\le N-|S|,\qquad 2|S|\le N .
$$

见 [`open_ten`](Lean/FourteenReturnMassFilm.lean#L83) 和 [`half`](Lean/FourteenReturnMassResult.lean#L52)。可以取固定 $D,B$ 的全体，也可以取固定 $B,C$ 的全体。两处都要记录具体落在哪些点上。只记两色的总人数，不能接合时间接口。

## 数目也沿时间传递

若 $R(f)=L(g)$，给 $f$ 的所有同出端实现走一步，其读数恰与 $g$ 的入端相同。反向也成立，故两类的总重相等。见 [`value`](Lean/FourteenGateTravelValue.lean#L71)、[`kstep`](Lean/FourteenGateTravelValue.lean#L84)。同时，旧的 $BC$ 诱导子图和新的 $BD$ 诱导子图用的是完全相同的顶点与边，见 [`support`](Lean/FourteenGateTravelResult.lean#L55)。代表元 $g$ 可自由选取，只须读数相接。

还可以把任意一端的同伴连同另一端一起数，得到更强的[联合上界](joined-gates.md)。当 $|S|=N/2$ 时，两个等大的集合之间没有任何空位。这会约束[沿途的相遇](time-splice.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
