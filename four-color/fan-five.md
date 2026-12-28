# 一个邻域如何映到时间五圈

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [三层窗口](tight-times.md) · [多数时刻](strict-majority.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

设 $x$ 是交替点。在它的邻点中，暂时只看[三层邻点](tight-times.md)。每个这样的 $y$ 在五个 $AB$ 层中都有唯一的缺口 $t_y$。按每次加二，把这五个时刻连成一个圈。

**若 $y,z$ 都是三层邻点，而且它们之间也有一条真实的边，它们的缺口必在时间五圈上相邻。** 每一个点只取一次标记，所有相邻关系同时成立。见 [`pick`](Lean/FourteenTightSlotsCircle.lean#L87)、[`unique`](Lean/FourteenTightSlotsCircle.lean#L91)、[`circle`](Lean/FourteenTightSlotsCircle.lean#L94)。

## 一　由覆盖恢复时刻

记 $t=t_y$。在五个 $AB$ 层里，一个 $D$ 多数和它随后引起的 $C$ 多数构成连续的一对。除去缺口，余下四个位置只能从头开始两两相接。

| 相对层号 | $t$ | $t+2$ | $t+4$ | $t+6$ | $t+8$ |
|---|---|---|---|---|---|
| $y$ 的读数 | 分歧 | $D$ 多数 | $C$ 多数 | $D$ 多数 | $C$ 多数 |

所以在完整的十层中，$D$ 多数集合恰为 $H_y=\{t+2,t+6\}$，见 [`two`](Lean/FourteenTightSlotsLabel.lean#L69)、[`label`](Lean/FourteenTightSlotsLabel.lean#L82)。

## 二　相邻点必须避免冲突

$y,z$ 共用同一个交替点，所以两缺口同奇偶。两者相同或相差四层时，$H_y,H_z$ 必有公共时刻，和相邻两点不能同时为 $D$ 多数相冲突。时间按模十读，只余下

$$
t_z=t_y+2\qquad\text{或}\qquad t_z=t_y-2 .
$$

见 [`around`](Lean/FourteenTightSlotsAround.lean#L80)、[`exclude`](Lean/FourteenTightSlotsCircle.lean#L57)、[`adjacent`](Lean/FourteenTightSlotsCircle.lean#L71)。非邻点可以同标。这个映射不要求单射，走过某条边后也允许马上沿反方向回来。

## 三　与旧整数权对接

$H_y$ 是一对间隔四层的多数时刻，在旧的模五高度中等于 $t_y+4$。两端同属这种长对时，高度差 $+2$ 取整数代表 $-3$，高度差 $-2$ 取 $+3$。这是[十层面和](two-defects.md)中已经固定的权。

$$
W(y,z)=
\begin{cases}
-3 & t_z=t_y+2,\\
+3 & t_z=t_y-2 .
\end{cases}
$$

见 [`long`](Lean/FourteenTightSlotsResult.lean#L62)、[`height`](Lean/FourteenTightSlotsResult.lean#L74)、[`slope`](Lean/FourteenTightSlotsResult.lean#L80)、[`magnitude`](Lean/FourteenTightSlotsResult.lean#L92)。这个选择保留了先前的全盘总量十，因而可以继续问[任意多个中心共能承担多少](odd-charge.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
