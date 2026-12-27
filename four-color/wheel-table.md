# 从临界图构造五轮和它的三角面表

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [非分离圈](peripheral.md) · [整数剥面](integer-disc.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

先把一个条件写在明处。称图满足 [`triangular`](Lean/ThirteenFillRimOther.lean#L23)，如果每个非分离无弦圈都恰好三边。它允许其他更长的圈。

**[`automatic_geometry`](Lean/ThirteenFillRimResult.lean#L30)**　在本工程的有限临界平面图上加这一条件，就能找到一个度五中心，排出它五个邻点的轮序，并给删中心图构造最短面表。删中心图的每条实边都能在表里找到，邻点按面相连，而且有三角形生成性质。

此处 [临界与平面](Lean/Reduction.lean) 有精确定义。临界是假定图不可四色，而支撑点数更少的子式均可四色。平面用所有子式中都无 $K_5,K_{3,3}$ 表述。证明研究的是反设的必要结构。我们没有在起点假定给定了一张嵌入图，也没有断言所有平面图都满足上述三角形条件。

## 一　为什么能避开两个点

若两个点 $a,b$ 隔开 $x,y$，先分别查看 $x$ 和 $y$ 所在的两块。用临界性排除单点割后，两块各自都能在本侧接起 $a,b$。见 [`bank_road`](Lean/ThirteenFillRimBank.lean#L51)。

取 $x$ 所在部分加上 $a,b$ 作为一侧，其余点加上 $a,b$ 作为另一侧。在两侧都补上 $ab$。为了证明其中一侧可着色，用另一侧刚得到的连路收缩出这条边。这样两个补边后的图各自都是支撑严格变小的子式，故各自可着色。见 [`side_minor`](Lean/ThirteenFillRimPiece.lean#L36)、[`side_coloring`](Lean/ThirteenFillRimPiece.lean#L59)。两份着色在接合处都把 $a,b$ 分开，重排颜色就能粘在一起。矛盾。[`critical_resilient`](Lean/ThirteenFillRimCritical.lean#L23) 因而给出[非分离圈检验](peripheral.md)所需的避点性质。

## 二　先有一条轮辐，怎样找出它两侧的点

固定中心 $v$ 和一条轮辐 $va$，任取另外一个支撑点 $b$。当中心至少有三个邻点时，还能选一个邻点 $c$ 不同于 $a,b$。避开 $v,b$ 接起 $a,c$，用两条轮辐闭合。所得闭走在 $va$ 上净次数不为零。

“在此边净次数为零”满足加法检验。若所有避开 $b$ 的非分离无弦圈在此边都为零，刚构造的闭走也会为零。因此有一个避开 $b$ 又经过 $va$ 的非分离无弦圈。见 [`in_ring`](Lean/ThirteenFillRimOther.lean#L29)。

用三角形条件，它有第三个点。再把这个第三点当作禁点重做一次，得到另一个第三点。若还有第三个公共邻点，在临界图中避开相应的三角形便得到三条绕路，和禁子式条件冲突。见 [`no_third`](Lean/ThirteenFillRimUpper.lean#L25)、[`exactly_two`](Lean/ThirteenFillRimTwo.lean#L27)。

由[度数界](Lean/Closure.lean)和临界性可取度五中心。这时每个邻点在这五点中恰有两个邻点。取 $a$ 和与它相邻的 $b,c$，剩下 $d,e$ 必须相连，且分别接向 $b,c$。[`ends`](Lean/ThirteenFillRimEnds.lean#L23)、[`five_order`](Lean/ThirteenFillRimWheel.lean#L44) 因此给出五轮的实际次序。这里只用了邻接与两端的选择。

## 三　怎样填上五圈

对已知五轮，只需要避开中心的非分离无弦圈为三角形，见 [`triangularAt`](Lean/ThirteenFillRimSurface.lean#L23)。定义性质 [`filled`](Lean/ThirteenFillRimAdd.lean#L23) 为存在一张由删中心图上的实三角形组成的表，表的逐边净流和所给闭走完全相同。空表满足，两个表相接保持可加性。每个被检验的三圈都可以用自身填充。

由 [`fill_all`](Lean/ThirteenFillRimSurface.lean#L26)，五圈边界也有这种填充。五圈顶点互异，逐边净流相同可转成五条边界边加若干对反向边的排列。[`make_surface`](Lean/ThirteenFillRimSurface.lean#L44) 由此构造面表。再取最短，使用[最短表的几何性质](integer-disc.md)得到开头的结论。

## 四　这个入口还差什么

给定五轮和三角形条件，面表已经可以构造。进一步需要说明在假设有反例时，为何能选到满足三角形条件的反例。特别是给一条长的非分离圈补弦，需要从禁子式定义证明补边仍然平面。即使这个入口成立，分组种数和每一份染色的时间演化仍是另一部分工作。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)

[圈的交叠](ring-intersections.md)与[整数检验表](integer-tests.md)已接通这里的几何缺口。[补弦定理](chord-minors.md)允许用字典序下降得到所需的三角形条件。[后续归约](real-reduction.md)把它和同一张表上五个起读位置的真实内部分组一起接回一般四色反设。
