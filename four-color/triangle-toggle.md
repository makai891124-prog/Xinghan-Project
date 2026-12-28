# 切换一张面，什么会乘四

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [公共边](shared-edge.md) · [面展开](face-expansion.md) · [不同次数的项](layer-balance.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

在三角面 $F=xyz$ 的三条边上，选与不选一律反过来，其余边不动。设切换前后的核为 $K,K'$，大小为 $k,k'$。我们说三处**两两可分**，指每一对都至少有一份核向量能区分它们。不同对允许用不同的向量。一份二值报告绝不可能同时给三个点互不相同的值。

## 一　只要有一对恒同，切换不会减重

记 $A$ 为切换前的模二邻接矩阵。若 $x,y$ 对全核恒同，存在一份响应 $r$ 满足

$$
Ar=e_x+e_y,\qquad r_x=r_y .
$$

第一式说，整个核都看不见的两点差，可以由矩阵的一次作用产生。第二式来自 $r^TAr=0$。Lean 直接在有限符号和中证明了这个像空间条件，见 [`image`](Lean/FourteenAlternatingResult.lean#L41)、[`response`](Lean/FourteenAlternatingResult.lean#L65)。

若还有某个核向量能把 $z$ 区分出来，必要时把它加到 $r$ 上，就能做到 $r_x=r_y=r_z$。设

$$
J(p)=p+(p_x+p_z)r
$$

在模二下计算。两次作用回到原值。对 $p\in K$，切换三条边带来的变动是 $(p_x+p_z)(e_x+e_y)$，刚好由 $r$ 补掉，反向也成立。见 [`normalize`](Lean/FourteenFacePairResponse.lean#L71)、[`twice`](Lean/FourteenFacePairShear.lean#L43)、[`bijection`](Lean/FourteenFacePairResult.lean#L56)。若 $z$ 也和 $x,y$ 恒同，原核全部保留。合起来得到 $k'\ge k$，见 [`capacity`](Lean/FourteenFacePairResult.lean#L67)。

## 二　反过来，何时一定减重

令 $t$ 为三对中恒同的对数，$k_0$ 数核中在这三处同值的报告。观察三个两点符号乘积，逐向量相加，得到

$$
4k_0=(1+t)k .
$$

三处同值时切换对向量无作用，因而 $k_0$ 在两边相同。再取 $p\in K,q\in K'$，对称性给出 $q^T(A+A')p=0$。所以这两份报告不可能在此面上合成三个不同的名字。若 $q$ 在三处有一处异号，另外两处就被迫在每份 $p$ 上相同。故一旦旧核两两可分，新核必在三处恒同。见 [`ratio`](Lean/FourteenTriangleRatioCount.lean#L75)、[`shared`](Lean/FourteenTriangleRatioShared.lean#L48)、[`opposite`](Lean/FourteenTriangleRatioShared.lean#L81)、[`collapse`](Lean/FourteenTriangleRatioFree.lean#L55)。

| 旧核上的三处 | 新核上的三处 | 核重 |
|---|---|---|
| 两两可分 | 三处恒同 | $k=4k'$ |
| 三处恒同 | 两两可分 | $k'=4k$ |
| 两边各有至少一对恒同 | 两边各有至少一对恒同 | $k=k'$ |

三行穷尽所有可能，见 [`ratio_cases`](Lean/FourteenTriangleRatioResult.lean#L48)。这个四来自三处可以独立变化的**两份差**，不依赖任何面积单位。

## 三　为什么恰有奇数个不减重的出口

逐个被选面看它有几对恒同，只有零、一、三这三种结果。奇偶性正好标出哪些面有恒同对。把数字加起来，共用边贡献两次，剩下的是 $D(T)$ 上的恒同边数。[公共边的奇偶律](shared-edge.md)说明它与 $|T|$ 同奇偶。由此，两两可分的被选面总有偶数张。若 $T$ 有奇数张面，可以删去而不减核重的位置数必为奇数。见 [`law`](Lean/FourteenFaceParityLawResult.lean#L66)、[`actual`](Lean/FourteenFaceParityLawResult.lean#L78)。

## 四　只指定一张面，能精确消去一部分项

固定面表中的一处 $F$。把包含和不包含这处的选择配在一起。若两边等重则正负相消，若一边是另一边的四倍，就留下较重一边的四分之三。较重一边恰好在 $F$ 上两两可分。因此

$$
4P=3\sum_{T:\ F\text{ 在 }K_{D(T)}\text{ 上两两可分}}(-1)^{|T|}k(T) .
$$

见 [`four_three`](Lean/FourteenFixedFaceResult.lean#L72)。这条等式适用于每一个指定面。若要在筛选结果上再指定第二面，必须证明切换第二面不会破坏第一面的筛选，或者补上破坏时的项。两次筛选的独立性还有待论证。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
