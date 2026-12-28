# 两次读数里，留下的是不是同一个点

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [原点簇与双控制](origin-notes.md) · [整块入象限](dual-control.md) · [只记总量](origin-mass.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

一次观测，选定一个标架和一个目标象限。用 $K(f,p)$ 表示标架 $f$ 的这个象限包含点 $p$。在[整块还原](dual-control.md)中，考察的是哪些标架容得下 $S$ 的全部点。这一页改用另一种观测资料，明确保留两次观测中**同一个点**的身份。

$$
E(S)=\{(f,g):\exists p\in S,\ K(f,p)\land K(g,p)\}.
$$

交换时刻不影响回答。对角项 $E(S)(f,f)$ 只问一次有没有点进入，见 [`swap`](Lean/FourteenJointHitRelation.lean#L41)、[`diagonal`](Lean/FourteenJointHitRelation.lean#L44)。两个对角项都为真，担任见证的点也可能各不相同。

## 一个能检验的充要条件

给一份记录 $A$，保留所有没有和它冲突的候选点

$$
R(A)=\{p:\forall f,g,\ K(f,p)\land K(g,p)\Rightarrow(f,g)\in A\}.
$$

有 $E(S)\subseteq A$ 当且仅当 $S\subseteq R(A)$，见 [`dual`](Lean/FourteenJointHitRelation.lean#L27)。要对**任意点集**都能还原，充要条件是每一个点 $p$ 都有一对观测，它们同时容纳的点只有 $p$。见 [`all_sets`](Lean/FourteenJointHitResult.lean#L14)、[`inverse`](Lean/FourteenJointHitRelation.lean#L67)。

充分性由查询这对观测直接得到。必要性可以这样看。若一个点无法单独圈出，把它从全集中删掉。原来由它见证的每一对都另有见证，所以删掉前后的数据完全相同。若只针对一张特定图，条件还能放宽，见 [`restricted`](Lean/FourteenJointHitResult.lean#L42)。

## 同一象限，转半圈

取第一架标架的两条坐标下界，再把两根轴一起转半圈，仍读 $++$。后一次给出原方向的两条上界。两次共同允许的点正好是一个矩形。别的目标符号对同样可用，见 [`turn`](Lean/FourteenHalfTurnWindow.lean#L28)、[`box`](Lean/FourteenHalfTurnWindow.lean#L36)、[`detect`](Lean/FourteenHalfTurnWindow.lean#L42)。

用闭象限，两个原点都取在 $p$，这个矩形就缩成单点。见 [`pinpoint`](Lean/FourteenHalfTurnWindow.lean#L63)、[`inverse`](Lean/FourteenHalfTurnWindow.lean#L70)。这个表述允许轴上的点归入两边。若按唯一符号读轴上的点，需要把归属规则也写进观测。对无限点集，这里没有把每点两架自动换成一条可数的跳跃路线。

在整数点阵中可以避免轴上的歧义。取任意非零整数向量 $b$ 作方向，两坐标取内积与行列式，再乘二。对每个点 $p$，每根轴按目标符号把阈值向外让一格。再对 $-b$ 做一次。所有格点读数都是偶数，所有阈值都是奇数。只有 $p$ 同时进入两架的指定象限，见 [`safe`](Lean/FourteenGridWindowPair.lean#L53)、[`narrow`](Lean/FourteenGridWindowPair.lean#L66)、[`point`](Lean/FourteenGridWindowPair.lean#L73)。

已知一份有 $N$ 个候选点的有限表，就有一份长 $2N$ 的标架表。每个点可独立选方向，观测时间可任意重排，仍能复原表内任意子集。见 [`length`](Lean/FourteenGridWindowResult.lean#L27)、[`all_clear`](Lean/FourteenGridWindowResult.lean#L39)、[`reconstruct`](Lean/FourteenGridWindowResult.lean#L51)。这里需要知道同一点的联合命中，或者有能直接回答这种询问的装置。

## 四个点与五个点

取 $(1,0),(-1,0),(0,1),(0,-1)$，再考虑加进 $(0,0)$ 得到的另一幅图。任一闭象限若包含中心，从中心向四个正交方向伸出的射线至少有一条一直留在象限里。所以仅问“是否有点进来”，两图总给相同的答案。仅问“是否全部进来”，中心又是两端的中点，仍分不出来。

整数标架上的两种相同和一种不同，分别见 [`same`](Lean/FourteenGridWindowRim.lean#L34)、[`universal_hidden`](Lean/FourteenGridWindowRim.lean#L54)、[`distinct`](Lean/FourteenGridWindowRim.lean#L46)。这是观测资料的区别。只给逐时刻的两个答案，无法补出丢掉的共同见证。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
