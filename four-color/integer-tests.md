# 漏掉一行，能否仍然检出非零环流

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [圈的交叠](ring-intersections.md) · [补弦与子式](chord-minors.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

给每条有向实边一个整数读数 $W(i,j)=-W(j,i)$。若存在顶点势 $\psi$ 使每条实边都满足

$$
W(i,j)=\psi(j)-\psi(i),
$$

就说 $W$ 可积分。沿任何闭走把这样的读数相加都为零。反向结论见[闭走与势](Lean/CoherentCircuit.lean)。

**[`detect_twice`](Lean/ThirteenCoverTwin.lean#L48)　有限支撑内每点至少三个邻点，删去至多两点后其余点仍相通。如果 $W$ 不可积分，至少有两个顶点集不同的非分离无弦圈给出非零读数。** 这个下界本身不用平面性。

## 一　删掉不同的点之后，用同一个零点

设 $S$ 是可供删去的一批顶点，$a$ 是 $S$ 外的一个支撑点。要求任给两个端点，都能在 $S$ 中找到和两者都不同的点，见 [`ample`](Lean/ThirteenCoverGlue.lean#L26)。

反设每个 $x\in S$ 删去后都有一份势 $\psi_x$。将每份势在 $a$ 处调到零。对 $x,y\in S$，沿避开 $x,y$ 的路从 $a$ 走到任一公共支撑点。两份势沿路的每次增量都等于同一条实边的同一个 $W$，故到达时仍然相等。见 [`agrees`](Lean/ThirteenCoverPinned.lean#L50)。

现在给每个顶点任选一份没有删掉它的势。要检验边 $ij$，再取一份同时没有删掉 $i,j$ 的势。由交叠处相等，这条边读数就是先前两个选择的势差。[`glue`](Lean/ThirteenCoverGlue.lean#L29) 给出全图的势。**每个点可用不同的局部来源，但一条实边的两个端点必须能回到同一份局部数据。**

## 二　用第一个坏圈选择第二次禁点

对一个指定禁点，非分离无弦圈上的零积分能推广到避开该点的所有闭走。理由是反对称读数只依赖逐边净流，见 [`same_total`](Lean/ThirteenCoverTrim.lean#L43)、[`additive_zero`](Lean/ThirteenCoverTrim.lean#L54)。接上[三路抵消](peripheral.md)得到 [`off_point`](Lean/ThirteenCoverPinned.lean#L32)。

因此若全图不可积分，上一节任何这样的 $S$ 中，都有一点 $x$ 和一个避开它的非分离无弦圈，圈上积分非零。

- 第一次，取一个支撑点作 $a$，取它的邻点作 $S$，得到圈 $D$。若支撑为空，一切读数已可积分。
- 第二次，取 $D$ 外部任一点作新的公共零点，把 $D$ 的所有点作 $S$。圈至少三个点，满足要求。所得圈 $E$ 至少漏掉 $D$ 上的一点，故顶点集确实不同。

两次一般使用不同的公共零点。只需保证同一次粘合里的所有局部势共用一个零点。

## 三　把检验写成有限的行

选每个顶点集的一条代表圈。[`ring_potential`](Lean/ThirteenCoverPath.lean#L50) 说明一圈读数为零时可以沿圈定势。圈无弦，所以顶点集相同的任何代表都读零，见 [`same_ring`](Lean/ThirteenCoverSame.lean#L26)。[`get_book`](Lean/ThirteenCoverBook.lean#L58) 用有限支撑说明这样一张表存在。它没有调用任何图分类数据。

对一行 $r$，在有向圈上累加 $W$ 得 $r(W)$。令 $U_{ij}$ 在 $i\to j$ 上为 $1$，反向为 $-1$，其余为零。把检验抽象成 [`atlas`](Lean/ThirteenCoverForm.lean#L52)，它包含以下要求。

1. 一行对整数读数线性，只依赖实边上的反对称数据，并在任何顶点势差上取零。
2. 对每对端点，$\sum_r |r(U_{ij})|\le 2$。
3. 对每份不可积分的 $W$，至少两行满足 $r(W)\ne0$。

这里按行的位置计数。以后对图做手术时，行可能成为若干闭走的带符号和，因此保留线性检验的表述。第一条中的“只依赖”特指比较两份都反对称的读数。

上一节已证明第三条。再加入禁子式平面性，由[每边至多两圈](ring-intersections.md)和简单圈每边至多一单位得到第二条。[`book.atlas_of`](Lean/ThirteenCoverResult.lean#L26)、[`get_atlas`](Lean/ThirteenCoverResult.lean#L44) 把三条要求装进同一张表。

**为何用绝对净次数**　两条路反向复用同一条边时，行内先抵消。不同的行则不能互相抵消，否则每条边的实际占用量就丢失了。这也解释了[十二项问题](twelve-defect.md)里要分清局部绝对值、带符号求和与整段整数环绕。这里的整数边读数与换色的十时刻记录仍有不同的定义域。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
