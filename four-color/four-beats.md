# 从整组的两色对半，到每份实现的四步复原

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [单点负闭路](solo-clock.md) · [十五步实例](one-point-loop.md) · [外沿根路](free-port.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

[单点交替](solo-clock.md)只谈计数。这里把它还原到一份份实际着色。固定这样的一个点 $x$，沿用 $A=00,B=11,C=01,D=10$。用 $p,q$ 表示相邻两份报告。

## 一　每一份实现都发生什么

在 AB 层，$p(x)=q(x)$。在 CD 层，$p(x)\ne q(x)$。这是对该组的每一份着色成立的事实，因为任意一份实际实现都会给其所在的颜色格至少贡献 1，见 [`supported`](Lean/FourteenFourBeatPoint.lean#L73)、[`same`](Lean/FourteenFourBeatPoint.lean#L77)、[`different`](Lean/FourteenFourBeatPoint.lean#L88)。

若下一次真实交接给出 $q,r$，则恰有 $r(x)=1-p(x)$。在这个点上，沿实际交接方向读到的局部变化完全确定。

$$
(p,q)\longmapsto(q,1-p),\qquad
A\longmapsto C\longmapsto B\longmapsto D\longmapsto A .
$$

所以任一条相应真实轨道在此点的相对颜色最小正周期恰为四。十步过去，两位同时反转。见 [`turn`](Lean/FourteenFourBeatPoint.lean#L101)、[`period`](Lean/FourteenFourBeatPeriod.lean#L84)、[`ten`](Lean/FourteenFourBeatPeriod.lean#L97)、[`actual`](Lean/FourteenFourBeatResult.lean#L106)。这个结论限定一个点的相对读数，没有断言整图四步复原。

## 二　同一份着色中的两条路

下标都按当前层起读位置重新排列。在这个点，保持 $p(x)$ 不变就会保持 $q(x)$，反过来也成立。若固定一份报告，在它的同号分量里反转另一份，便不可能既改变 $x$ 又留在原五位组里。

因此在每一份实现里有下列两条同号路，见 [`locked`](Lean/FourteenFourBeatLock.lean#L75) 与 [`twoPaths`](Lean/FourteenFourBeatPins.lean#L98)。

* 在 $p=p(x)$ 中，$x$ 接到某个 $Y_j$ 或 $Z_2$。
* 在 $q=q(x)$ 中，$x$ 接到某个 $Y_j$ 或 $Z_4$。

为什么是这两个第三点？固定 $p$ 时，[五位表](five-phases.md)中只有 $Z_2$ 还直接读取 $q$。固定 $q$ 时，其他四位由三角形关系锁住，只有 $Z_4$ 还能变化。假如相应的路不存在，翻转整个分量会留下原组所有读数，却只改变了 $x$ 上的一个比特。

## 三　零区还可以再缩小

在同一份实现中有更具体的限制。

| 起点读数 | 必须能够抵达 | 在这一份报告中不能抵达 |
|---|---|---|
| $p(x)=0$ | $Y_2$ 或 $Y_3$ | $Y_0$ |
| $q(x)=0$ | $Y_0$ 或 $Y_4$ | $Y_2$ |

第一个第三点满足 $p(Z_2)=1$，第二个满足 $q(Z_4)=1$，在相应零区都不能作终点。由[指定交接规则](five-phases.md)，从 $Y_2$ 出发的 $q=0$ 分量会保留 $p$。若它包含 $x$，则交接时 $r(x)=p(x)$，与第一节矛盾。要把同样的推理传给 $p$，可以按整份报告相等作筛选，从相邻层取到一份以它为第二份报告的着色。证明见 [`misses`](Lean/FourteenFourBeatAvoid.lean#L73)、[`before`](Lean/FourteenFourBeatAvoid.lean#L85)、[`other`](Lean/FourteenFourBeatAvoid.lean#L100)、[`zeros`](Lean/FourteenFourBeatResult.lean#L73)。

特别当 $x$ 读到 A，两行在同一份着色上同时成立。这里尚未断言两条路径除了 $x$ 外没有交点，其他读到 A 的点也有可能同时参加两条路。

[两条根路如何选中同一个 A](twin-roots.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
