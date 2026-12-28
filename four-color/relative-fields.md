# 相邻两簇共用一个开关，所有开关可以独立选择

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [标价场主文](frame-fields.md) · [四根交叠](four-root-current.md) · [切断检验](silent-cut.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

马凯起初追问，方向和量值分离后，哪些位置真的共享一种变化？现在有了一个可以精确回答的版本。把颜色写成两位

$$
A=00,\qquad B=10,\qquad C=11,\qquad D=01.
$$

固定第一位 $\mu$。在只走同值点的条件下，能互相走到的点称为一簇。第一位为零的簇内只有 $A,D$，为一的簇内只有 $B,C$。只在图的实际边上工作。

若已经有一份合法着色，任何同第一位的新着色都只能在每簇内把第二位全部翻转，或全部保留。原因是同簇边的第二位必定相反。**但是站在两簇交界处，只看得出两端有没有相对翻动。** 整体一起翻和一起不翻，看见的相对关系相同。

## 一　给相对关系下指令

在每条跨簇边上，要求相对翻动或保持。把要求翻动的边记作 $F$。局部检验只有三条。

* 换端点读，要求不变。
* 同第一位的边不翻。
* 一个三角面上若有两条跨边，两者的要求相同。

这些条件当然必要。两条跨边有一个公共点，另两点同值且由第三条边接通，所以另两点的绝对翻动决定相同。

**在所用的五边界面表上，这些条件也充分。** 令

$$
J(x,y)=[xy\in F]\,(\mu(y)-\mu(x)).
$$

三角面中若一条边被选中，另一条跨边也被选中，沿面相加恰好抵消。见 [`across_corner`](Lean/FourteenRelativeLocal.lean#L46) 和 [`closed`](Lean/FourteenRelativeLocal.lean#L62)。对这张表[作整数积分](local-integrals.md)，任选一个顶点作零，得到 $p(y)-p(x)=J(x,y)$。把 $h(x)=p(x)\bmod2$ 当作是否翻动第二位的决定，就有

$$
xy\in F\iff h(x)\ne h(y).
$$

见 [`potential`](Lean/FourteenRelativeIntegral.lean#L27)、[`lift`](Lean/FourteenRelativeIntegral.lean#L41) 和 [`equivalence`](Lean/FourteenRelativeIntegral.lean#L69)。两份满足相对要求的决定，在任一连通区域内要么全同，要么全反。见 [`agreement`](Lean/FourteenRelativeResult.lean#L58)。没有假定一开始就能辨认远处的绝对方向。

## 二　为什么可独立决定的单位是相邻簇对

给每一对实际相邻的异值簇任意选一个开关，以零簇在前、一簇在后。凡两簇的接触边，统一执行同一个决定。任何三角面都自动通过局部检验。于是**所有开关可同时实现**，见 [`prescription`](Lean/FourteenRelativeZone.lean#L55)、[`free`](Lean/FourteenRelativeZone.lean#L69)。

反过来，有了顶点决定 $h$，同一簇内处处相同。两条边只要两侧分别接在同一对簇上，相对决定必定相同，哪怕在图上相距很远。因此局部可行方案恰好是这些按簇对给出的方案。见 [`same`](Lean/FourteenRelativeZone.lean#L40)、[`factor`](Lean/FourteenRelativeResult.lean#L38) 和 [`all_choices`](Lean/FourteenRelativeResult.lean#L48)。没有接触的簇对不会影响任何边。

这里最有分量的是充分性。在一般图中，若把各簇缩成点后出现环，沿环随意要求恰有一条边相对翻动，就无法实现。在本项目的盘上，沿每张面能抵消的整数增量可以积分。这一步替我们承担了全局相容性的证明。

## 三　放回颜色与面符号

把原色第二位异或 $h$。同第一位的相邻点同时翻或同时保持，仍然异色。第一位不同的边始终异色。见 [`valid`](Lean/FourteenRepaintBit.lean#L49)。

看三方向读数。原来方向为零的边依然为零。选中的跨边把方向一与二互换，模三看就是取负。没选中的跨边方向不动。一张面恰在它的跨边被选中时反号，见 [`negative`](Lean/FourteenRepaintBit.lean#L66)、[`report_rule`](Lean/FourteenRepaintFace.lean#L50)。所以翻面簇的形状也被确定了。

## 四　如果边界必须完全复原

取 $P$ 为零点，令所有接触五条圈边的簇对开关关闭。沿圈走一遍，每个圈点都不会改变。这里锁住的是两簇之间**所有位置的接触**，即使只有一处在外圈。没有在圈边相接的簇对仍然可以独立选择。

[`pin`](Lean/FourteenRepaintIndependent.lean#L34) 与 [`independent`](Lean/FourteenRepaintIndependent.lean#L50) 同时保证合法着色、五圈保持、逐面读数正确。[`exhaust`](Lean/FourteenRepaintResult.lean#L59) 保证同一张图上所有固定第一位、固定五圈的合法重填都能如此表达。这里的固定第一位是逐个顶点固定，范围包括所有内部点。

下一步[把所有重填放进同一次分离检验](silent-cut.md)。可以在没有列出任何阻挡路径的情况下，直接指出哪两处接触提出了相反的要求。

[放开第一位的精确判据](change-field.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
