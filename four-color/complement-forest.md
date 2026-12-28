# 一侧全能接回外圈，另一侧恰好没有圈

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [一般归约](real-reduction.md) · [去掉颜色后的场](frame-fields.md) · [反向构造](free-region.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

这个结论可以从十层表里单独拿出来使用。取[原归约](real-reduction.md)中删掉轮心的三角面圆盘，外圈为 $Y$。把支撑上的顶点分成 $P$ 和补集 $Q$，只要求**每张三角面都碰到 $P$**。Lean 直接在有向面表上检查这一条件。无需把一切由三条边围成的三角形都当作实际的面。

以下三句话等价。

1. 每个 $P$ 点都可以只经过 $P$ 点走到外圈。
2. 支撑在 $Q$ 上的任何整数闭流，其每条边的净量都为零。
3. $Q$ 诱导的图是森林。具体地说，删掉任一条 $Q$ 内部边后，无法再在 $Q$ 中从这条边的一个端点走到另一端。

整数形式见 [`iff_flow`](Lean/FourteenDualRegionResult.lean#L58)。直接使用删边和绕路的形式见 [`iff_root`](Lean/FourteenCycleForestPath.lean#L76)。顶点按原图身份计，路径可以复用顶点。只要是四种颜色的合法着色，任取两色作为 $Q$，三角面中三个颜色互异，便自动满足这个条件，见 [`outside`](Lean/FourteenCycleForestTwo.lean#L39)、[`complementary`](Lean/FourteenCycleForestTwo.lean#L49)。

## 一　先把边的净量写成面与面的差

用有限有向边表 $D$ 表示整数流。允许重数，反向表示负数。净量是

$$
J(a,b)=\#(a,b)-\#(b,a).
$$

“闭”表示对任何顶点集，流出与流入的净量之和为零，非零边只在原图上。支撑在 $Q$ 是对 $J$ 的要求，因此一条边正走一次再倒走一次，不影响支撑。

用圆盘的[整数面权分解](Lean/ThirteenFaceWeightResolve.lean)给每条有向边配整数 $T(a,b)$。在同一个面的三条正向边上 $T$ 相同，面表中没有的方向上 $T$ 为零，并且

$$
J(a,b)=T(a,b)-T(b,a).
$$

这一步使用原归约中实际边和面表的对应、五圈及面表最小性，见 [`resolve`](Lean/FourteenDualBandsField.lean#L47)。不能把一个带洞的表直接代进来。

## 二　在另一侧传递零

对 $P$ 点 $a$，经过它的每条边都有 $J=0$，所以边两侧的面权相同。用[点周围的传递](Lean/ThirteenFaceWeightAround.lean)即可沿该点的一圈面走。外圈点有一个朝外的空方向，给出零。沿任意一条 $P$ 路，这个零一直传下去，见 [`carry`](Lean/FourteenDualBandsField.lean#L60)、[`grounded`](Lean/FourteenDualBandsField.lean#L70)。

由此还得到逐边定位。若某条 $Q$ 边有非零净量，至少有一侧的第三点属于 $P$，且它在 $P$ 中无法接回外圈，见 [`witness`](Lean/FourteenDualBandsLocate.lean#L35)。所以第一句推出第二句。

## 三　从绕路构造闭流

若删掉 $Q$ 中一条边以后仍有绕路，就沿原边走一次，再沿绕路走回来。得到闭流，原边的净量恰为一，因为绕路不允许使用删掉的边。见 [`path`](Lean/FourteenCycleForestPath.lean#L39)、[`no_detour`](Lean/FourteenCycleForestPath.lean#L54)。这给出第二句到第三句。

反向要从一个未接回的分量直接构造有净量的边，见[围住自由区域](free-region.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
