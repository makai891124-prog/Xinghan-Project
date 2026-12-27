# 表外部分怎样接回，十步记录会改变吗？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [隐藏路径](hidden-paths.md) · [三点控制](small-control.md) · [两次五步](two-halvings.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

在平面五圈上选定同边界的最短有向三角面表 $S$。把表中出现过的点称为可见点。保留轮心 $v$ 和可见点之间全部原有的边，其他名字留作孤立点，记为 $G_S$。见 [`reduced`](Lean/ThirteenTableCoreGraph.lean#L33) 和 [`wheel`](Lean/ThirteenTableCoreGraph.lean#L47)。

**空间上**，若有限支撑的原删心图已经有一份合法底色，在 $G_S-v$ 上找到的每份合法着色，都能逐点保留表内读数延回原删心图。因此

$$\mathrm{DoubleUse}(G,v)\iff\mathrm{DoubleUse}(G_S,v).$$

**时间上**，从表内读数相同的两份初色出发，在两个删心图上各自重算每一步的双色分量，任何一轮的十时刻记录在每个可见点上都一样。这个结论不要求预先选定一套公共根路径。

## 一　从同一接点取同一个颜色

对任一表外点 $u$，取和它在表外连通的所有点，再找与这批点相邻的全部表内点，记为 $B(u)$。若 $a,b\in B(u)$ 不同，沿表外走法能从 $a$ 到 $b$，中途不经过第三个可见点。[路径替换定理](hidden-paths.md)说明 $a,b$ 必须相邻。这样 $B(u)$ 是团。同一表外连通块中各点给出同一个集合，见 [`attached.clique`](Lean/ThirteenTableCoreAttach.lean#L48) 与 [`attached.equal`](Lean/ThirteenTableCoreAttach.lean#L58)。

固定原删心图的一份合法底色 $c$，以及表内的新着色 $d$。因为接点成团，$c$ 与 $d$ 在这些接点上分别两两不同。对接点逐个对齐，若当前颜色和目标不同，就交换这两种颜色。前面已经对齐的颜色不受影响，见 [`align_part`](Lean/ThirteenTableCoreAlign.lean#L36)。

取换名时只依赖同一组接点和同样的 $c,d$，没有给每个表外点各自挑选互不相干的换名。见 [`adjust_spec`](Lean/ThirteenTableCoreAdjust.lean#L39)。在可见点使用 $d$，在表外用这张换名表作用于 $c$。

| 边的位置 | 异色为何保持 |
|---|---|
| 两端可见 | 新着色本来合法 |
| 两端都在表外 | 用的是同一个单射换名 |
| 只有一端可见 | 可见端在接点团上，换名后的底色恰好等于目标颜色 |

见 [`extend_proper`](Lean/ThirteenTableCoreExtend.lean#L33)。五席都可见，故原有重复配对的相等关系不变，得到 [`double_exact`](Lean/ThirteenTableCoreDouble.lean#L33)。若整张图连同轮心已在 $G_S$ 上着好色，轮心也可以用原先那一色接回，见 [`restore_center`](Lean/ThirteenTableCoreDouble.lean#L46)。这里证明的是延拓存在，未断言表外延拓唯一。

## 二　一份静态等价怎样传到下一帧

只在开始时做一次路径比较还不够。换色之后，原来通的路可以断，原来分开的两段也可以接到一起。

假定在某一时刻两份着色在可见点一致。任取两种颜色，以“顶点属于这两色之一”为允许条件。在同一批可见点上，两图对该条件的判断一致。因此由 [`matchOn.root`](Lean/ThirteenTableCoreRoot.lean#L35)，从同一个可见根出发，在两图上到达的**可见点集**相同。这一刻的换色就在相同的可见点上交换相同的两色。由 [`matchOn.switch`](Lean/ThirteenTableCoreRoot.lean#L48)，下一时刻仍可作同样比较。

第 $n$ 步的根和调色板由项目的五步规则共同指定。逐步归纳给出 [`matchOn.steps`](Lean/ThirteenTableCoreTime.lean#L33)、[`matchOn.role`](Lean/ThirteenTableCoreTime.lean#L42)。两图可以使用不同的有限支撑表，只需各自确实覆盖边端点。每个可见点都出现在两份支撑中，见 [`covered`](Lean/ThirteenTableCoreTime.lean#L48)，因此五步后按角色恢复颜色的操作也逐点相同，见 [`matchOn.half`](Lean/ThirteenTableCoreTime.lean#L55)。

对五步段数再归纳。令 $c_n,d_n$ 是两图各自经过 $n$ 段后的起始着色。用第 $n$ 段和下一段拼出十个时刻，得到

$$
\forall n\in\mathbb N,\;\forall a\in S,\quad
\operatorname{tape}_G(c_n,c_{n+1},a)=
\operatorname{tape}_{G_S}(d_n,d_{n+1},a).
$$

这里 $a\in S$ 表示 $a$ 是可见点。形式陈述 [`matchOn.ten`](Lean/ThirteenTableCoreRounds.lean#L50) 给的是两个时间函数相等，[`history_reduced`](Lean/ThirteenTableCoreResult.lean#L66) 直接接到此前的起点记录。任何仅依赖指定可见顶点这些读数的计算都得到同样结果。它不保证表外顶点的行为相同，也不保证两图的全部初始实现数量相同。

## 三　如果以最小反例为起点

采用项目已有的 [Critical 定义](Lean/Reduction.lean#L159)。原图不可四色着色，而支撑更短的子式都可四色着色。删去轮心得到底色。若有轮心外的支撑点 $i$ 从未出现在表中，删 $i$ 后可给整张较小的图着色。这份颜色同时也是 $G_S$ 上的合法着色。按第一节接回，得到原图四色着色，和假设冲突。

所以每一张最短表都会出现所有轮心以外的支撑点，见 [`critical_visible`](Lean/ThirteenTableCoreCritical.lean#L33)。于是删心图的全部实边都在表中，同一顶点的全部实邻点沿面相连，见 [`critical_edges`](Lean/ThirteenTableCoreCritical.lean#L48) 和 [`critical_links`](Lean/ThirteenTableCoreCritical.lean#L55)。这给[十四面下界](fan-contradiction.md)补上了此前另列的邻点连接假设，入口为 [`critical_fourteen`](Lean/ThirteenTableCoreResult.lean#L52)、[`critical_fans`](Lean/ThirteenTableCoreResult.lean#L58)。

这里仍然从**已经给定的平面五圈和有向面表**出发。选取最短表可能改变面数，不能把某张原表上的十二个出现位置自动认成最短表上的位置。原先的[十二项结论](twelve-defect.md)独立保留。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)

[整数剥面](integer-disc.md)进一步推出可见部分的整数三角形生成。[可见分组与原图控制位](visible-masks.md)证明了表内的两块出口与三块控制位的逐点对应。
