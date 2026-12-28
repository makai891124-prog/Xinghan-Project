# 五份读数能否围成一圈

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [标价与观测](valuation-atlas.md) · [回文面](mirror-faces.md) · [接回实际着色](open-orbit.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

## 一　从哪里升维

马凯最初问，点、定位的过程和给出的读数，能否先分开看。这里试一次相反方向的操作。每次只给一个点写一位，但把它在五份报告里的读数一起保留。这个点就有一个五位地址。不同的点可以有同一地址。**同一点无论参加多少个三角面，只能用它自己的那个地址。**

删去中心，沿盘的外边界依次写 $0,1,2,3,4$。取五份二值报告 $p_0,\ldots,p_4$。要求 $p_i$ 在外面恰好亮起 $i-1,i+1$，下标按五循环。把这个边界叫 $D_i$，下标指的是中间隔开的那个位置。

两份报告能拼接，意思是原图每条边在这两份报告里至少有一份两头不同。给顶点同时读出两位，就有了一份合法的盘上着色。考虑以下五对

$$
0\longrightarrow2\longrightarrow4\longrightarrow1\longrightarrow3\longrightarrow0.
$$

**不可能五对都能拼接。** 见 [`five`](Lean/FourteenSquareTurnResult.lean#L136)。对内部报告没有预设产生方式。这里只需一张有向三角面表，每一面三边真实存在，内部边正反成对消掉以后恰好剩下五条外边。

## 二　在同一张三角面上数三条边

任取三角形。一份报告只要有一位搭档能与它拼接，就不能在三角形上全同。否则搭档的一位要把三点两两分开。所以每份都有唯一一条两头相同的边。两份能拼接，它们选出的同号边就不同。

若三份的同号边各不相同，三份逐点异或在这张面上必定恒定。沿每条边恰好两位变化，异或的奇偶保持。见 [`shared`](Lean/FourteenSquareTurnShared.lean#L131)、[`constant`](Lean/FourteenSquareTurnLogic.lean#L127)。

## 三　选两把复合的尺

$$
X=p_0\oplus p_1\oplus p_3,\qquad
Y=p_1\oplus p_2\oplus p_4.
$$

在 $X$ 的三份里，$3$ 与 $0,1$ 各自能拼接。若 $X$ 在本面变化，$0,1$ 必须选中同一条同号边。在 $Y$ 的三份里，同理，若 $Y$ 变化，$1,2$ 必须选中同一条。两件事同时发生，$0,2$ 就不能拼接了。见 [`choice`](Lean/FourteenSquareTurnChoice.lean#L123)、[`one_line`](Lean/FourteenSquareTurnChoice.lean#L129)。

因此五对若都能拼，每张三角形的两个坐标至少一个恒定。它在方格平面上只占一条线段或一点，有向面积为零。

## 四　看外圈

| 位置 | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| $X$ | 1 | 1 | 0 | 0 | 0 |
| $Y$ | 0 | 1 | 1 | 0 | 0 |

五个点依次是 $(1,0),(1,1),(0,1),(0,0),(0,0)$。最后一个点重复，仍然沿单位方格绕了一周。见 [`start`](Lean/FourteenSquareTurnResult.lean#L113)、[`next_pair`](Lean/FourteenSquareTurnResult.lean#L120)、[`rim`](Lean/FourteenSquareTurnArea.lean#L139)。

每条有向边 $uv$ 记 $X(u)Y(v)-X(v)Y(u)$。面上三条相加是二倍有向面积。把所有面加起来，公共边上的两份记录严格相消，合计必须等于外圈的二。可前面每一面都给零。这个矛盾见 [`all_faces`](Lean/FourteenSquareTurnArea.lean#L131)、[`five_open`](Lean/FourteenSquareTurnResult.lean#L127)。

## 五　这一步留下的自由在哪里

这只是一次闭合检验。若走到最后时，外面又读回 $D_0$，里面却换了一份新的 $p'_0$，第五对可以和 $p'_0$ 相接。这也是当初说的“位置复原”和“颜色复原”之间的差别。[把最后一对留空](mirror-faces.md)会读出一笔有方向的差额。[接回实际问题](open-orbit.md)说明它如何约束所有可能的起点。多轮能否一直避开出口，仍要另证。

[把五份报告同时放进更高维](higher-view.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
