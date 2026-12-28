# 只看两个坐标都能沿同号路径到达外圈的面

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [方格坐标](square-loop.md) · [哪些面有面积](mirror-faces.md) · [真实着色](open-orbit.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

一个给出非零面积的面，可能躲在离外圈很远的地方。只看它附近，很难看清它是否和外圈的读数有关。这里给出一种严格的选法。

对两个复合坐标 $X,Y$ 分别操作。以 $X$ 为例，保留从某个外点出发，沿 $X$ 值始终相同的路径能到达的点。记所保留的集合为 $U_X$。外点本身也保留。$Y$ 有自己的 $U_Y$。

**只数三个顶点同时在 $U_X\cap U_Y$ 中的回文面，正向比负向仍多两处。** 对 $X$ 与 $Y$ 的两条通路可以不同，路径经过之处无须同时保持两个坐标。

## 一　把变化量拿出来

给有向边 $uv$ 写整数

$$
w_X(u,v)=
\begin{cases}
X(v)-X(u),&u,v\in U_X,\\
0,&\text{其余情形}.
\end{cases}
$$

相邻同值的两点必同进同出。若三角形上有一个顶点未保留，另外两点即使同时保留，也都和被舍去的点取反值，因而彼此相同。故这张面三条边上的 $w_X$ 全为零。若三个点全保留，三条边读到原来的差。两种情况下，绕一面总和都为零。见 [`follows_tied`](Lean/FourteenTetherAreaStream.lean#L125)、[`off_face`](Lean/FourteenTetherAreaStream.lean#L152)、[`flat`](Lean/FourteenTetherAreaLift.lean#L119)。

## 二　保留边界，重新积分

在本项目的三角盘条件下，逐面零环流的整数差可以恢复为全盘的整数势。把第一个外点的值校准到 $X$，其余外点也都保留了原读数，因为五条外边的差没有改变。见 [`primitive`](Lean/FourteenTetherAreaLift.lean#L140)。

对 $Y$ 同样处理。这里并不需要两个新势在内部仍只有零和一。只用到每张面上的坐标差。

## 三　同时比较两个坐标

二倍有向面积是两条相继边的坐标差组成的二阶行列式，见 [`determinant`](Lean/FourteenTetherAreaNet.lean#L119)。若三个顶点全在两个保留集内，面积保持。其余每张面至少有一个坐标的差全部归零，故面积为零。于是原先的总面积恰好等于保留部分的总面积，见 [`cut_face`](Lean/FourteenTetherAreaNet.lean#L125)、[`conserved`](Lean/FourteenTetherAreaNet.lean#L151)。

对[四对能拼起来的五份报告](mirror-faces.md)应用这条恒等式，得到 [`anchored_count`](Lean/FourteenTetherAreaResult.lean#L127)、[`two`](Lean/FourteenTetherAreaResult.lean#L139)。计数仍按面表位置。这个结论需要的盘条件比只看内部边相消多，Lean 使用 `StripFlow.sheet` 恢复整数势。

“能到达”严格指这两个复合坐标各自的同号路。它没有把两条路说成原来四色交换中的某两条指定根路，也没有断言所有内部回文面都能单独删去。这里消去的是被舍弃部分的**合计有向面积**。

[在四个坐标中同时积分](time-volume.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
