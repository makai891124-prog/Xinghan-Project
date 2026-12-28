# 当一位读数确定整张图

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [同一张图的两个根](root-pair.html) · [十层计数](ten-grids.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

沿用[单点闭路](solo-clock.md)的交替点 $x$。先不要求它的邻点有任何特定结构。在固定的层和固定的五位组中，完整着色写成两份报告 $(p,q)$。本层共有 $N$ 份，取在真实五位组上得到的十层表，所以每层的份数相同。

取任意一份实现。在 $x$ 上，第一位 $p(x)$ 就确定了第二位 $q(x)$，因为本层要么是 $AB$ 各半，要么是 $CD$ 各半。同一份第一位读数的整个集合恰有 $N/2$ 份实现。见 [`doubled`](Lean/FourteenTinyFiberResult.lean#L34)。

于是有一条分界线。

* 如果 $N=2$，在该层给出 $p(x)$ 就唯一决定两份完整报告，见 [`one`](Lean/FourteenTinyFiberOne.lean#L69)、[`by_center`](Lean/FourteenTinyFiberOne.lean#L78) 和 [`either`](Lean/FourteenTinyFiberResult.lean#L60)。
* 如果同一层发现两份不同的实现保留了 $p(x)$，就必有 $N\ge4$。见 [`four`](Lean/FourteenTinyFiberResult.lean#L43)。这个结论允许两份着色只在一个很远的点上不同。

计数时怎样防止重复？在同一条件内，再按一个能区别这两份实现的条件拆分。可取“等于第一份完整实现”。两边各自包含见证，所以各至少有一份。见 [`separate`](Lean/FourteenTinyFiberOne.lean#L34)、[`lower`](Lean/FourteenTinyFiberOne.lean#L47) 和 [`unique`](Lean/FourteenTinyFiberOne.lean#L59)。用到的是分组的精确大小，单条轨道上看见两帧并不自动满足这个条件。

## 一次换色给出的信息

若双色交换所用的两种颜色有一位相同，这次交换在全图上保留那一位。对交替点，保留任一位就保留两位。若有这样一个分量避开 $Y,Z$，交换后便得到另一份同组实现，且在 $x$ 处完全不变。于是 $N\ge4$。见 [`intact`](Lean/FourteenAllPinsAxis.lean#L36)、[`check_axis`](Lean/FourteenAllPinsAxis.lean#L45)。这里的四种色对是 $AC,AD,BC,BD$。

若本层已有一个经过 $x$ 的[三点联合表](three-readings.md)，任何一对颜色的组内交换都保留这三个点。因此在 $N=2$ 时，**全图任意双色分量**都得触及 $Y$ 或 $Z$。见 [`from_three`](Lean/FourteenAllPinsGlobal.lean#L37)、[`every`](Lean/FourteenAllPinsGlobal.lean#L54)。对于[奇数个对边的三层邻域](joint-layers.md)，这在五个 $CD$ 层上逐层成立，见 [`all_cd`](Lean/FourteenAllPinsGlobal.lean#L62)。

下一步可以从两个方向追问这两份实现。[怎么拼接它们](splice-arrows.md)？[一条双色路是否还有绕道](complement-forest.md)？

[去掉交替点前提](small-mass.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
