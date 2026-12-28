# 四个根能不能只在不同的地方分别出现？

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [从两簇读出一条有向路](strip-current.md) · [相对开关](relative-fields.md) · [九点图](moving-path.html) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

同一个点可以报出两次不同的身份。第一次按 $AC,BD$ 分，第二次按 $AB,CD$ 分。只说某个点属于 $AC$，并没有说它能沿 $AC$ 走到 $R$。如果两次都指定真实的根，我们还能强迫四种身份组合在同一个局部出现吗？

**可以。** 沿用[上篇的输入](strip-current.md)，只取一份标准实现，并要求 $Q,T$ 通过 $BD$ 相连。下面的四个集合都是实际的连通分量。

| | $N$ 为 $Q$ 的 $AB$ 根 | $K$ 为 $S$ 的 $CD$ 根 |
| --- | --- | --- |
| $L$ 为 $R$ 的 $AC$ 根 | $A$ | $C$ |
| $M$ 为 $Q$ 的 $BD$ 根 | $B$ | $D$ |

存在一条内边和它的两张侧面，四个点恰好各占一格。共边要么为 $AD$，要么为 $BC$。另两个点之间没有额外的邻接要求。见 [`corners`](Lean/FourteenFourRootsBox.lean#L41)、[`four_roots`](Lean/FourteenFourRootsResult.lean#L52)。没有出口会迫使所需的 $BD$ 连通成立，见 [`necessary`](Lean/FourteenFourRootsResult.lean#L58)。

## 一　只给一对簇标价

先让 $N,K$ 是任意满足[两簇约定](strip-current.md)的集合。给有向边赋值

$$
u(x,y)=[x\in N,y\in K]-[x\in K,y\in N].
$$

一次只给这一对簇标价。即使相同的色组在别处也有接触，那里只要不属这两个分量，就读零。每张面上的三次增量之和都为零。沿[面表积分](local-integrals.md)，得到顶点整数 $p$，满足 $p(y)-p(x)=u(x,y)$。见 [`step`](Lean/FourteenPairMeterScale.lean#L39)、[`integral`](Lean/FourteenStripFlowSheet.lean#L34) 和 [`build`](Lean/FourteenPairMeterScale.lean#L51)。

把别处全都记成零，实际提出了很强的要求。若一条路能绕过两簇之间的全部直接接触，却又把某一条接触边的两端接通，就会同时要求这两个点的差等于零和一。见 [`scale.cut`](Lean/FourteenPairMeterScale.lean#L71)。

## 二　一处交叠怎样带有正负号

以第一对 $L,M$ 产生的电流 $j$ 测量第二对 $N,K$ 的单位增量。内边每条取一次，写

$$
I(L,M;N,K)=\sum_{xy}j(x,y)\,u(x,y).
$$

一个非零项已经同时要求两组都在**同一条边**上发生过渡，且原来两张侧面的第三点归属不同。调转边的读法，两个因子一起反号，所以总量没有方向选择的任意性。见 [`symm`](Lean/FourteenPairMeterValue.lean#L32)、[`evaluate`](Lean/FourteenPairMeterValue.lean#L37)、[`test`](Lean/FourteenPairMeterValue.lean#L52)。

将 $p$ 代入上一篇对任意权成立的等式，得到 $I=p(b)-p(a)$。只要第二对簇在 $QR,ST$ 上的增量为零，就有

$$
I=p(S)-p(R)=u(R,S).
$$

这里两个端点各自有两种可能，它们在第二次观测中的值分别相同。见 [`joint`](Lean/FourteenPairMeterJoint.lean#L28)。量尺能消掉第一次读数中无关的端点变化。

## 三　整张交叠表只有一个单位

仍固定 $L,M$，让 $N$ 遍历所有 $AB$ 分量，$K$ 遍历所有 $CD$ 分量。$QR$ 属于同一个 $AB$ 分量，$ST$ 属于同一个 $CD$ 分量。上式同时给出

$$
I(L,M;N,K)=[R\in N]\,[S\in K].
$$

见 [`table`](Lean/FourteenFourRootsTable.lean#L38)。若用根点给分量编号，同一个分量的不同根点会得到相同的答案。按**分量身份**去重后，表里只有一个一，其余全为零。零允许局部的正负贡献抵消，一也允许有多个正项和负项。

## 四　能不能在走的过程中绕开这一处

取 $N,K$ 为开头的指定根。入口和出口在量尺上相差正一。任何沿上篇的箭头从入口走到出口的路，都必须有一步让 $p$ 严格上升。这一步从 $N$ 进入 $K$，在交叠表里贡献正一。见 [`mandatory`](Lean/FourteenPairMeterResult.lean#L50) 和 [`any_route`](Lean/FourteenFourRootsResult.lean#L36)。形式化允许先限制哪些有向边能走，只要仍有路，限制后的范围内就有这样的见证。

若这一步是 $A$ 到 $D$，按该方向读的第三点在 $M$，只能为 $B$，它与 $A$ 相邻便属于 $N$。另一侧为 $C$，与 $D$ 相邻便属于 $K$。$B$ 到 $C$ 时同理可取得另两色。四格中的身份都落实到真实路径。

这份证明固定了一个时刻。换色后，一些点仍报相同颜色却已离开原来的根区。整数一对每份满足条件的实现分别成立，见证边能否固定还要另证。接着[固定一位读数](relative-fields.md)，系统地改变另一位。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
