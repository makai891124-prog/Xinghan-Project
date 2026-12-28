# 给两处各定一个名字，别处还有没有自由

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [两份一位报告](two-readings.md) · [从标记还原](mark-lift.md) · [只看零边](one-edge.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

固定一份第一位场 $\mu$ 和一份能与它共同实现的内边标记 $T$。任取一张面上的异位边 $xy$，也就是 $\mu_x\ne\mu_y$。它一定存在，因为每张面上都能看到两种值。现在给 $x,y$ 各自的第二位任选零或一。

在[完整归约场景](real-reduction.md)中，**两处的四种选择都可实现。每种选择在删点图的支撑上都只对应一份着色。** 见 [`four`](Lean/FourteenOrbitResult.lean#L90)。

## 为什么它们都能实现

由[精确补全](mark-lift.md)先得到任意一份着色。在第一位相同的所有点上统一地交换第二位，或者都不交换。两个第一位值可以独立决定。这是四个色名的一次整体置换。相邻点仍异色，两侧第三点是否同色也不改变，所以没有一处标记改变。见 [`rearrange`](Lean/FourteenOrbitCalibrate.lean#L65) 和 [`preserved`](Lean/FourteenOrbitCalibrate.lean#L80)。

因为 $x,y$ 分属于两组，每组拿一个点校准就够，见 [`prescribed`](Lean/FourteenOrbitCalibrate.lean#L98)、[`choose`](Lean/FourteenOrbitResult.lean#L66)。

## 为什么不能在远处再独自改名

先在 $xy$ 上对齐两份实现。任一相邻面的第三点 $z$ 与 $x,y$ 之一第一位相同。相邻且第一位相同，第二位就必须相反。于是这张面也对齐。见 [`incident`](Lean/FourteenOrbitAcross.lean#L73)。

再沿已经对齐的面跨一条内边。

- 跨的是异位边，同样的理由定出新第三点。
- 跨的是同位边，两侧第三点第一位都与边端相反。旧第三点的第二位已知，标记恰好告诉我们新第三点要不要取另一个第二位。见 [`transfer`](Lean/FourteenOrbitTrack.lean#L89)、[`across`](Lean/FourteenOrbitAcross.lean#L89)。

同一张面也可以在换一个角度后再次遇见。这里比较的是两份已存在的实现，因此只需证明对齐能传播，绝不以“沿一条路能走下去”代替无矛盾的存在性证明。[`propagation`](Lean/FourteenOrbitAcross.lean#L104) 在相邻面之间传递等式，[`unique`](Lean/FourteenOrbitResult.lean#L73) 调用归约场景中的连通性把它传到每个实际顶点。

## 四种选择与四色存在是两个计数

这个四是给定两份相容报告后，两个首位组内部可以怎样命名。它没有证明某张图能找出相容报告。甚至在一个三角形上，固定第一位分成一对和一个单点，也有这四种命名，实际只使用三个色名。

换回开始时的观察者。只拿着每点和每边各一位，他仍可回答任意两个实际位置是不是同色。要回答某个点是我们先前叫作哪一个的颜色，还需两处校准。这两个提问损失的信息不同。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
