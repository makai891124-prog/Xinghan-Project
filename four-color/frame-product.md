# 让属于同一个区域的点簇在乘积空间中会合

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [一条边的十二种选择](twelve-frames.md) · [沿边回返](walking-closure.md) · [原点簇](moving-origin.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

把每个区域记成一个顶点。两个区域有一段公共边时连边，仅在角上碰一下不连。从一个区域走到另一个区域记成有向边。下面保留每处观测的区域归属，允许任意跳跃、交换访问次序。一对区域若有多段接触，在简单图中选一段即可。也可以对每段都作相同的局部选择。

设有向边集为 $E^{\to}$，一条边可用的标准标架集为 $D$，其中有[十二个选择](twelve-frames.md)。把一次整体选择放在

$$
\Omega=\prod_{e\in E^{\to}} D .
$$

这个高维空间可以看作每一时刻独立选择以后，把访问相同有向边的时刻合在一起。这里用到的是离散乘积。每条有向边只保留一个标准选择。连续标架、同样读数的其它标架和任意重复次数在这一步都没有参与计数。

## 不给区域预先配色，直接在这个空间里分区

一架标架 $A_e$ 在两小片上给出一对读数 $(a_e,b_e)$。定义两类约束。

* 同一条边交换两侧后，使用反向标准标架。这样 $a_{\bar e}=b_e$，见 [`opposite`](Lean/FourteenOriginAtlasSpace.lean#L36)。
* 对每个区域 $x$ 及每个符号对 $c$ 定义一个集合 $C_{x,c}$，收集所有从 $x$ 出发的边都读出 $a_e=c$ 的整体选择。在 $x$ 至少有一条边时，这四个集合彼此不交，见 [`unique`](Lean/FourteenOriginAtlasSpace.lean#L62)。

要让 $x$ 只保留一种读数，就取四个集合的并。要让每个 $x$ 都有这个性质，就对所有区域取交。设第一种约束给出的集合为 $B$，最后要求

$$
B\ \cap\ \bigcap_x\ \bigcup_{c} C_{x,c}\ \ne\ \varnothing .
$$

同一符号可以在不相邻区域反复用。对相邻的两区，若它们都选中同一符号，交换两侧的条件会强迫同一架标架读出两个相同的符号，这在十二个选择中不可能。见 [`partitions`](Lean/FourteenOriginAtlasSpace.lean#L57)、[`all_edges`](Lean/FourteenOriginAtlasSpace.lean#L65)。

## 能否构造性地来回走

给定一个满足上述条件的整体选择，沿一份含所有边端点的有限表，为每区找第一个邻区，读出自己一侧的符号。换表、改次序都不影响这个答案。没有邻区的孤立点约定为 $--$。见 [`valid`](Lean/FourteenOriginAtlasRead.lean#L51)、[`order_free`](Lean/FourteenOriginAtlasRead.lean#L72)。

反过来，已知每区的相容读数，对每条有向边，按两侧的有序对挑唯一标准标架。解码再编码得到原标架簇，编码再解码在孤立点采用约定标签时得到原读数。见 [`inverse`](Lean/FourteenOriginAtlasResult.lean#L34)。这是一对明确的构造。没有把所有连续标架与四个标签作一一对应。

## 还差哪一步

上述乘积中最后的交集非空，恰好等价于这张图有一个至多用四种标签的合法着色。见 [`iff_intersection`](Lean/FourteenOriginAtlasResult.lean#L30)。换成项目用的[平面性谓词](Lean/Reduction.lean#L67)和[全称命题](Lean/Bridge.lean#L148)，见 [`four_iff`](Lean/FourteenOriginAtlasResult.lean#L39)。与去心圆盘出口问题的对应见 [`exit_iff`](Lean/FourteenOriginAtlasResult.lean#L44)。

这个推导同样适用于抽象的非平面图。试把五个顶点两两连边。每条边仍然有十二种局部选择，五个顶点却必须有五个互不相同的标签。因此单独增加候选标架的数目，或在每条边上分别选择，都不能证明最后交集非空。还要让平面结构真正发挥作用。[沿边回返](walking-closure.md)给出一种检验整体相容的办法。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
