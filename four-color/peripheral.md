# 只查非分离无弦圈，能控制哪些整数环流

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [跨表比较](compare-tables.md) · [五轮构造](wheel-table.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

上一节已经有面表。这一节倒过来问，能从真实图的哪些闭走开始构造面表？

取有限支撑 $s$，假设指定至多两个禁点后，任意两个剩余支撑点之间仍有避开禁点的路，记为 [`resilient`](Lean/ThirteenPeripheryDeep.lean#L17)。在这里，[`peripheral`](Lean/ThirteenPeripheryTest.lean#L17) 指至少三边的简单无弦圈，删掉其全部顶点后，支撑内还剩点且余部连通。我们没有预先画出哪些圈是面。

给定闭走的性质 $P$，它要接受空表，并满足 [`additive`](Lean/ThirteenPeripheryAdd.lean#L17)。具体说，若 $A,B$ 都被接受，任意 $C$ 满足每条有向边上

$$
\operatorname{flow}_C(i,j)=\operatorname{flow}_A(i,j)+\operatorname{flow}_B(i,j),
$$

那么 $C$ 也被接受。这里净流是正向次数减反向次数，可以用负数。取一项为空表即可看出，具有相同逐边净流的两次记录可以互换。我们没有假定所有性质都满足这两条。

**[`test_at`](Lean/ThirteenPeripheryTest.lean#L35)　固定 $x\in s$。若所有避开 $x$ 的非分离无弦圈都被接受，那么避开 $x$ 的每条闭走都被接受。** 这一结论不需要平面性。证明里用到的有限性是取极值，无需列出圈的各种类型。

## 一　尽量扩大所避开的区域

假设存在一条避开 $x$ 的坏闭走。保持 $x$ 在连通区域 $S$ 里，并保持还有一条坏闭走避开 $S$。每次把相邻的一点并入 $S$，直到再并入任何相邻点都会让所有剩余闭走通过检验。支撑有限，[`maximize`](Lean/ThirteenPeripheryMax.lean#L22) 保证可以停下来。

在避开最后这块 $S$ 的坏闭走中选长度最短的 $D$。若中途重复顶点，在此拆成两段闭走。若有弦，用同一条弦以相反方向闭合两段。两种操作都恢复原来的净流，至少有一段仍坏，与最短性冲突。零边、一边、两边也不可能坏。见 [`shortest.circuit`](Lean/ThirteenPeripheryChord.lean#L49)。

令 $B$ 是紧贴 $S$、又在 $S$ 外的点。**$B$ 中所有点都在 $D$ 上**，否则可把漏掉的点并入 $S$。见 [`lastRegion.must`](Lean/ThirteenPeripheryMax.lean#L40)。

## 二　三条路可以共用一段

若有一个支撑点 $z$ 既不在 $S$ 也不在 $B$，从 $z$ 向 $S$ 走，记第一次进入 $B$ 的点 $a$。再避开 $a$ 取 $b$，避开 $a,b$ 取 $c$。[`three_contacts`](Lean/ThirteenPeripheryReach.lean#L35) 证明可得三个不同接触点和对应路径，路径内部不遇 $S$ 和 $B$。**不要求三条路径内部互不相交，也不要求 $z$ 在圈外。**

按 $D$ 的循环次序将三个点命名为 $a,b,c$，把 $D$ 分成弧 $U_{ab},U_{bc},U_{ca}$。从 $z$ 到三个点的路记为 $R_a,R_b,R_c$。在有向净流上相加

$$
(R_a+U_{ab}-R_b)+(R_b+U_{bc}-R_c)+(R_c+U_{ca}-R_a)=D.
$$

每一括号是一条闭走，都避开 $S$，并且避开第三个接触点。比如第一条避开 $c$，所以把 $c$ 并入 $S$ 后，它仍是一条合法待检闭走。根据 $S$ 的极大性，它已通过检验。另两条同理。于是 $D$ 也通过，矛盾。形式证明见 [`order_three`](Lean/ThirteenPeripheryOrder.lean#L20)、[`separate`](Lean/ThirteenPeripheryOrder.lean#L30)、[`three_sum`](Lean/ThirteenPeripherySum.lean#L17)。

同一路段出现多次时，等式按**同一条实边**合并系数。消去的是每条选定路径正反两次的贡献，不用给公共路段指定唯一归属。这正是整数读数能处理路径复用的原因。

## 三　坏圈只可能是非分离圈

所以在 $S$ 外的每一个支撑点都属于 $B$，进而都在 $D$ 上。删掉 $D$ 后余部正是 $S$，它连通且含 $x$。这样 $D$ 本来就属于最初通过检验的那批圈。见 [`lastRegion.ring`](Lean/ThirteenPeripheryTest.lean#L23)。

这个分解只承诺保留逐边整数净流。例如“存在同净流的三角形填充”满足要求。若关心特定顶点在某一轮是否改色，还要另行证明这个读数能由净流决定。此处没有把十时刻记录直接当成可加量。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
