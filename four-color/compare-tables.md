# 换一张面表，对边会不会更少

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [可见分组](visible-masks.md) · [非分离圈](peripheral.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

同一个分量在不同面表里可能接触不同的三角形。要把最短表里得到的十四面下界带回原表，光知道最短表的总面数最少还不够。我们要比较**指定位置的出现次数**。

固定平面五轮，删中心后固定五条有向边的净边界。面表允许重复使用真实三角形，内边按相反方向成对相消。取面数最少的一张表 $F$，另取任意同边界表 $T$。给原图上的点做任意二值标记 $J$。一个三角形恰有一个角被标记，就记下这个角的对边一次。用 $L_J$ 表示总次数。

**[`trace_min`](Lean/ThirteenCompareTrace.lean#L52) 证明对每一种标记都有 $L_J(F)\le L_J(T)$。** 选择最短表不依赖标记。可以反复换标记，仍在同一张表上比较。对所有最短表互用两次得到 [`trace_unique`](Lean/ThirteenCompareSeen.lean#L58)。这里没有推出两个表逐面相同。

## 一　先确定最短表内的三角形

保留 $F$ 出现过的顶点和它们之间的原图实边。对这个图上的任意整数环流 $D$，[整数剥面](integer-disc.md)能逐边消去。现在要记住每次消去的系数。[`on_disc`](Lean/ThirteenFaceWeightResolve.lean#L54) 给出有向边上的整数 $T_{ij}$，每张面的三个有向边取同值，不在表内的方向取零，并且

$$
T_{ij}-T_{ji}=\operatorname{flow}_D(i,j).
$$

若流只支撑在一个完全子图 $K$ 上，$K$ 外每个点的所有相邻面系数相等。理由是经过该点的实边净流为零，围绕该点的相邻三角形又能连起来。遇到边界，缺失的反向边把系数钉在零。见 [`weights.around`](Lean/ThirteenFaceWeightAround.lean#L46)、[`weights.at_rim`](Lean/ThirteenFaceWeightQuiet.lean#L40)。

把 $K$ 与周围系数全零的点放到一侧。若另一侧还有点，两侧之间只能经 $K$ 接触。利用最短表的分离性质，[`weights.held`](Lean/ThirteenFaceWeightHeld.lean#L30) 排除了另一侧。把这个结论用在任意实三角形的单位环流上，取一条非零边，它旁边某个非零面第三角也在这三个点中。故**可见子图中每个实三角形确实在表里出现，方向可以相反**。见 [`facial`](Lean/ThirteenFaceWeightFacial.lean#L36)。这个结论没有覆盖表外顶点。

## 二　把逐面费用写成有向边读数

先对 $F$ 中每张面指定整数费用。[`calibrate`](Lean/ThirteenCalibrationPrescribe.lean#L49) 逐次剥掉有单侧边的面，逆序恢复时调节那条边，让三个有向读数之和恰好等于费用。每次反向读数取负，不扰动已恢复各面。

若费用非负且对角的置换不变，上一节保证可见子图上的任何实三角形，绕读一周恰得费用或它的负值。对表内所有三角形相加，内边消掉，边界读数固定。因而 $F$ 的总费用不超过可见子图内同边界的其他填法。见 [`least_cost`](Lean/ThirteenCalibrationLeast.lean#L44)。

## 三　表外点怎么送回来

现在取一张面里恰有一个被标记点时费用为一，其余为零。固定所有可见点。对每个表外点，查看其所在表外连通分量接触的整组可见点。

- 有同标记接触点时，按相同选择函数选取一个。
- 只有异标记接触点时，从这组中选一个。
- 没接触点时，统一送到一个预定边界点。

表外分量接触的可见点两两相邻，所以每条边投影后仍是一条边或坍缩为一点。更细的一步是同一表外分量的点共用同一组接触点。若投影后的面仍有两种标记，每个角的标记都保留了。反之若有一个表外点被迫换标记，整个面会投到单色一侧，无法制造新的费用。见 [`sendTo`](Lean/ThirteenComparePick.lean#L61)、[`send_keeps`](Lean/ThirteenCompareMixed.lean#L60)、[`entry_bound`](Lean/ThirteenCompareTrace.lean#L45)。

坍缩的面可删去，净边界不变。[`retraction.lower`](Lean/ThirteenCalibrationLower.lean#L49) 将费用比较推广到原表。这就给出第一段的不等式。投影可以依赖 $J$，结论所比较的两张表始终相同。

## 四　同三个点能否在所有表里找到

只标记一个点，费用就是这个点出现的次数。[`seen_min`](Lean/ThirteenCompareSeen.lean#L50) 说明最短表中的每个点都在任何同边界表中出现。于是 [`seen_unique`](Lean/ThirteenCompareSeen.lean#L54) 保证所有最短表的可见点集一致。

对一个自由 BC 分量 $J$，三角形不可能三个角都在 $J$ 内。因此接触它的面数为 $L_J+L_{\neg J}$。分别比较后得到 [`star_min`](Lean/ThirteenCompareStar.lean#L51)。这个和与十二项问题里的 $L_J$ 要分开，恰有两个角在分量内的面只贡献第二项。

沿用[可见分组](visible-masks.md)中的三块、无双重复用反设。在持久的控制块里，对满足 `StarRun` 的控制分量，[`persistentBC.all_tables`](Lean/ThirteenCompareThree.lean#L67) 给出两层信息。

1. [`sameThree`](Lean/ThirteenCompareThree.lean#L54) 先选三个互异的分量顶点，三点由两条实边连通。这**同三个点**在每张同边界表里都出现。
2. [`witnessed`](Lean/ThirteenCompareStar.lean#L63) 在每张表上至少有十四个接触面，并有相应的可见邻接见证。

反过来，若三块中的每个候选都缺少这样三个公共点，或能为它找出一张接触面少于十四的表，[`missing_double`](Lean/ThirteenCompareResult.lean#L74) 给出双重复用。用一张给定的原表检查三个块的局部条件也够，见 [`few_original`](Lean/ThirteenCompareResult.lean#L83)。这里仍未证明三块时一定能找到这种缺口。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
