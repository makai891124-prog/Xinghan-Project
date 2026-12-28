# 三份记录的分歧，被迫集中在同一个内点

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [三簇判据](field-clusters.md) · [局部标架](frame-fields.md) · [七面实验](frame-fields.html) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

给同一张有向面表三份内部平衡的符号 $\sigma,\tau,\rho$，三份记录的边界零点集合两两不同。逐面相乘，定义

$$
T_x(\sigma,\tau,\rho)=\sum_{f\ni x}\sigma_f\tau_f\rho_f\pmod3.
$$

**如果每个内点都给零，便有一份可以补回中心的着色。** 这是 [`triple_exit`](Lean/FourteenTripleFieldTriple.lean#L41)。出口可以来自其他翻动，不能推断乘积本身就带有相邻两零。

**如果无法补回中心，任取三处互异的席位，再各自任选一份仅在该席归零的记录，必有同一个内点给出非零的三重读数。** 五席各有可选的真实实现，见 [`located_at`](Lean/FourteenTripleFieldLocated.lean#L37)、[`each`](Lean/FourteenTripleFieldLocated.lean#L59)、[`any_three`](Lean/FourteenTripleFieldLocated.lean#L70)。这里的内点允许随三份实现一起变化。

## 一　以第一份为参照

令 $A=\{f:\tau_f\ne\sigma_f\}$，$B=\{f:\rho_f\ne\sigma_f\}$。只比较真实面上的符号。两次变化单独都合法，见 [`exchange`](Lean/FourteenTripleFieldDelta.lean#L72)、[`potential`](Lean/FourteenTripleFieldDelta.lean#L83)、[`change`](Lean/FourteenTripleFieldLive.lean#L49)。

把每张面按是否属于 $A,B$ 分成四类。每类在内点 $x$ 的净量，指这一类的原始 $\sigma$ 符号相加，再取模三。总净量为零，按行、按列相加也都为零。由此得到一张只剩一个自由量的表。

| 与第一份比较 | 第三份相同 | 第三份相反 |
| --- | --- | --- |
| 第二份相同 | $r$ | $-r$ |
| 第二份相反 | $-r$ | $r$ |

为什么这个 $r$ 可以直接读取？逐面乘积在两次变化次数为奇数时把原符号反过来，所以四格对三重读数分别贡献 $r,r,r,r$。模三下 $4r=r$。这一步见 [`product_flip`](Lean/FourteenTripleFieldProduct.lean#L37)、[`mixed_read`](Lean/FourteenTripleFieldProduct.lean#L49)、[`four_parts`](Lean/FourteenTripleFieldResult.lean#L41)。

## 二　假设每个内点都给零

四格各自在内部平衡。反设没有出口。我们还需要知道哪些格对边界可见。

先看两次都改变的格。倘若它在边界也没有净量，那么两批变化 $A,B$ 的交叠在全表每一点都没有净量。由[两簇方格的对角线结论](field-clusters.md)，单翻后的两份边界读数必须整体相反。它们就有完全相同的零点集合，这和选取方式冲突。见 [`not_silent`](Lean/FourteenTripleFieldLive.lean#L70)、[`live`](Lean/FourteenTripleFieldLive.lean#L83)。

把第二份整体反号，零点集合不变，原来“第二份相同、第三份相反”的格现在变成两次都改变的格。第三份整体反号同理。于是得到三个互不共面的可翻簇，每一个都在边界可见，与三簇判据冲突。这里用到的是同一张符号表上真实的三簇，见 [`partition`](Lean/FourteenTripleFieldProduct.lean#L67) 和 [`triple_exit`](Lean/FourteenTripleFieldTriple.lean#L41)。

## 三　把非零读数放回空间

反设没有出口，取三份异席实现。必有一个内点 $x$ 使 $r\ne0$。四格在这个点的净量全都非零，所以每格至少有一张与 $x$ 相接的真实面。见 [`hit`](Lean/FourteenTripleFieldResult.lean#L49)、[`joint_point`](Lean/FourteenTripleFieldResult.lean#L63)。四格是互斥的，四个见证面不可能重合。仅仅分别找得到第二份改变过的点、第三份改变过的点、两份都改变过的点，提供的信息要少得多。

以这个内点为中心，保持第三张记录不变，连续改动前两份的公共部分，会怎样改变 $T_x$？这让原来的时间问题有了一个可在每次换色后、每个顶点上重新计算的量。由十步回返能否迫使某三个异席场在**所有**内点同时归零，仍不清楚。

## 四　七张面就可以看出量词的区别

按下列顺序取五圈 $P,Q,R,S,T$ 和两个内点 $X,Y$ 的定向面

$$
PQX,\quad QRX,\quad RYX,\quad XYP,\quad RSY,\quad STY,\quad TPY .
$$

三份内部平衡的符号可以取成

| 记录 | 依次七张面 | 五圈上唯一的零 |
| --- | --- | --- |
| 第一份 | $+,-,+,-,+,+,+$ | $Q$ |
| 第二份 | $-,-,+,+,-,+,+$ | $S$ |
| 第三份 | $-,-,+,+,+,+,-$ | $T$ |

乘积在 $X$ 周围总和为 0，在 $Y$ 周围总和为 $-1$。但第一份只要一起翻前两张面，$Q,R$ 就同时归零，内部仍平衡。一次三重检验失败，并不说明没有出口。

这个小盘只用于[手算和交互](frame-fields.html)，没有假定它满足项目同表场景的全部条件。它示范了交叠、内点平衡及读数的可逆性。一般存在性没有用这个例子代替证明。

接着读[三阶绕数](winding-field.md)、[允许留空的两簇](blank-faces.md)与[不可绕过的跨根边](root-strip.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
