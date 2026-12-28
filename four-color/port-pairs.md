# 两个单位之间，什么才是等价的一簇

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [面和与区域不等式](face-cuts.md) · [两条共同的迹](common-routes.md) · [九点实验](two-units.html) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

把“在某个读数下等价”与“能放在同一个位置上”分开。这一篇的等价类由一种**不能搭配**的关系产生。

固定每张面的整数和 $Q_f\in\{-2,2\}$，全盘总和为二。写

$$
r(A)=M(A)-c(A).
$$

这是区域 $A$ 至少要从五圈索取多少输入的下界，可以为负。先假定已有某两条不同圈边各输入一单位的实现。这里暂不要求相邻。由[上一篇](face-cuts.md)和 [`realize`](Lean/FourteenPortPairsBill.lean#L81)，一对不同的圈边 $i,j$ 能共同支付，当且仅当对所有区域

$$
r(A)\le [i\text{ 贴着 }A]+[j\text{ 贴着 }A].
$$

有解就有 $r(A)\le 2$。由容斥和割容量的不等式，

$$
r(A)+r(B)\le r(A\cap B)+r(A\cup B).
$$

这是 [`super`](Lean/FourteenPortPairsNeed.lean#L60)。下面的两次推理都只用同一个不等式。

## 一　先把完全不能用的位置剔掉

全盘索取二。任何两个索取二的区域，其交、并也索取二。于是所有索取二的区域都有一块共同的最小区域 $K$。Lean 在原面表的有向边位上做有限归纳，得到 [`smallest`](Lean/FourteenPortPairsCore.lean#L91)。只比较面表实际包含的位置。

每一对能支付的圈边都必须贴着 $K$。先称贴着 $K$ 的圈边为可用。下面还会证明它确实能跟另一条不同的边一起支付。

## 二　不能搭配，为什么会有传递性

给定两个可用位置 $i,j$。它们不能共同支付，当且仅当存在一个区域索取一，却两者都没有碰到。索取二的区域不可能成为反例，两条可用边都贴着它。见 [`certificate`](Lean/FourteenPortPairsClasses.lean#L45)。

现在 $i,j$ 不能搭配，$j,k$ 也不能搭配。分别取见证 $A,B$。这两份见证可以完全不同。它们的并仍然避开 $j$，而 $j$ 可用，所以并至多索取一。交与并合起来至少索取二，交就至少索取一。交避开了 $i,k$，于是它们也不可能搭配。见 [`trans`](Lean/FourteenPortPairsClasses.lean#L62)。

因此，在可用位置里，把“同一位置或不能搭配”作为关系，它自反、对称、传递。见 [`equivalence`](Lean/FourteenPortPairsClasses.lean#L81)。两个不同位置能搭配恰好意味着属于不同类。只要已有一对能支付的不同位置，任一可用位置至少能与其中一条搭配。否则传递性会推翻已有的那一对。见 [`partner`](Lean/FourteenPortReachResult.lean#L53)。

## 三　五圈上只剩两个很短的检查

按顺序记圈边 $PQ,QR,RS,ST,TP$。一份标准删点着色在五圈读到 $A,B,A,C,D$。**本篇固定** $A,B,C,D$ 分别编码成 $0,2,3,1$。于是五条有向边的读数是

$$
0,\ 0,\ 1,\ 0,\ 1.
$$

所以 $RS,TP$ 确实是能共同支付的一对，不是一个额外猜测。见 [`standard`](Lean/FourteenCommonEdgePanel.lean#L71)、[`available`](Lean/FourteenCommonEdgePanel.lean#L76)。它们属于不同等价类。

- 如果 $ST$ 可用，从 $RS$ 经 $ST$ 就能走到 $TP$。
- 如果 $PQ,QR$ 都可用，从 $TP$ 经 $PQ,QR$ 也能走到 $RS$。

两端异类，一路经过的位置全都可用，必有相邻的两个位置异类。这两个相邻输入给出中心出口。见 [`chain_exit`](Lean/FourteenPortPairsResult.lean#L67)。

**若全图不能着色，最小区域 $K$ 必须碰 $RS,TP$，避开 $ST$，在 $PQ,QR$ 中至多碰一条。** 见 [`support`](Lean/FourteenPortPairsResult.lean#L57)。这是必要条件。没有断言其余情形就一定不能着色。即使限定在同一份面和中，相邻两输入也是一种指定的出口形式。对全体着色重新选择颜色编号的自由，在这里已经拿掉。

## 四　怎样直接看见这块最小区域

固定一份相容的边表 $W$。从贴着 $RS,TP$ 的面出发。在一张面里沿三个角循环，随时可以改看它的另一条边。若当前面的有向内边 $xy$ 读数**小于一**，就可以从这里跨到另一张面。

这样能走到的面恰好组成 $K$。因为一个区域索取二，当且仅当它包含两条输入且每条朝外的内割边都写满 $+1$。从起始面出发无法离开任一个这样的区域。反过来，可达集自己也具有这两个性质。见 [`characterization`](Lean/FourteenPortReachClosed.lean#L70) 和 [`least`](Lean/FourteenPortReachPath.lean#L74)。

这就把所有面集上的量词换成了沿边走。换一份同面和、同输入的实现，可跨过的边可以不同，到达的区域却逐面完全相同。见 [`common`](Lean/FourteenPortReachResult.lean#L45)。由 [`available_at`](Lean/FourteenPortReachResult.lean#L73)、[`open_exit`](Lean/FourteenPortReachResult.lean#L79)，可直接用这个过程检验第三节的条件。[九点实验](two-units.html)中的“最小区域”按钮就按这个规则工作。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
