# 把五个时间切口与两种空间根合在一起

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [切口定理](same-turn.md) · [同根定理](twin-roots.md) · [七个定值](seven-fixed.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

回到从一般问题归约得到的五邻点局面。假设整盘无出口。任选非空五位组，若有一个交替点 $x$，每个邻点都是[三层邻点](tight-times.md)，而且按面表计的对边数为奇数，就得到以下联合限制。

**先选定一个方向。在五个 $AB$ 时刻 $i$ 上，都能选出一张真实三角面 $xyz$，使以下条件同时成立。**

* 这条有向对边在时间五圈上对应 $i$ 与 $i+2$，先后关系服从统一选定的方向。
* 本组的第 $i$ 层，所有实现中 $z=C$。第 $i+2$ 层，所有实现中 $y=D$。
* 在第 $i+1$ 层，三点只能是 $(C,A,D)$ 或 $(D,C,A)$。两行各占一半。
* 在每一份中间层实现中，$y$ 的 $AC$ 路与 $z$ 的 $AD$ 路[共同选中一个外圈 A 根](twin-roots.md)。第一行同抵第 2 席，第二行同抵第 0 席。保持该组的双色交换无法跨越两行。

面表选择见 [`real_triangle`](Lean/FourteenJointFanSelect.lean#L35)、[`select`](Lean/FourteenJointFanSelect.lean#L42)，合在原局面的结论见 [`common`](Lean/FourteenJointFanResult.lean#L45)、[`required`](Lean/FourteenJointFanResult.lean#L51)。此外，[六种双色路](six-paths.md)在同一张选定的面上成立。

## 可直接检验的排除条件

每个 $CD$ 时刻都是这样的中间层，见 [`each`](Lean/FourteenJointFanSelect.lean#L53)。因此，只要找到一个这样的层，使保持五位组的[放宽双色操作](two-orientations.md)可以从任一份实现到达其余所有实现，就能排除这类奇数邻域。见 [`test`](Lean/FourteenJointFanResult.lean#L70)。这一排除条件只用表与有向面表。共同根的识别另外用到了无出口假设和真实交接。

## 还需要哪一种信息

对边的另一侧第三点仍可取 $B$ 或跟随 $x$。分组之外的换色可能把我们带往另一张表。即使某个五位组与其相反的组满足这一节的全部必要条件，整张图仍可能另有出口。另一类难点是交替点可能根本不出现，只出现[多点负闭路](cycle-length.md)或三色分歧。以上各步均未把这些情形省去。

[用计数和互补森林推出两种无绕路限制](path-pair.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
