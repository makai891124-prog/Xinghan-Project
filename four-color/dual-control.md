# 一个图形与它允许的全部坐标架

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [原点簇](moving-origin.md) · [双控制互动图](dual-control.html) · [共享一架坐标](whole-quadrant.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

取一个 L 形，拐角朝右上方。约定它无论怎样转动坐标架，整块始终留在 $++$ 象限。若它能自己挑原点，这个要求做得到。再把图藏起来，只给观察者所有能做到这一点的标架。观察者能认出凹口吗？

[打开互动图](dual-control.html)，转动标架，试试固定原点、改变目标象限、加入方向、交换次序。最后切换“整块取交”和“保留两簇”。两种办法用的是同一张图和同样的四个符号。

## 从图形往标架走

给定一对正交单位向量 $u,v$，把目标象限的两个符号吸收到 $u,v$ 的正负里，得到 $n_1,n_2$。只要

$$
o\cdot n_i\ \leq\ \inf_{p\in S}p\cdot n_i,\qquad i=1,2,
$$

这架坐标就收下整个 $S$。反过来也成立。两个方向彼此垂直，所以两项可以同时在界上取等。两项都多让开一点，连开象限也能做到。非空有界图形在任一方向上都有有限下界，空集对原点没有限制。这里原点可以跳到图形外。

因此，**先任意给出各时刻的转角，图形依然可以逐时刻选原点，终身保留原先的象限**。每块独立选时，任意预定标签都可实现。Lean 的 [`one`](Lean/FourteenRotatingFieldBound.lean#L28)、[`always`](Lean/FourteenRotatingFieldBound.lean#L38)、[`all_shapes`](Lean/FourteenRotatingFieldBound.lean#L45) 直接用两坐标的上下界，指标可以是任意集合。两坐标的阈值在实平面上合成唯一原点，这一步用了正交基。

## 从标架往图形走

固定目标标签，写 $Q_F$ 为标架 $F$ 的对应闭象限。定义两步操作

$$
\mathcal F(S)=\{F:S\subseteq Q_F\},\qquad
\mathcal R(A)=\bigcap_{F\in A}Q_F .
$$

这里恰有一道双向关系

$$
A\subseteq\mathcal F(S)\ \Longleftrightarrow\ S\subseteq\mathcal R(A).
$$

增加图形中的点，可用标架只会减少。增加标架，可能留下的点只会减少。见 [`dual`](Lean/FourteenDoubleControlRelation.lean#L26)、[`reverse_order`](Lean/FourteenDoubleControlRelation.lean#L20)、[`restrict`](Lean/FourteenDoubleControlRelation.lean#L23)。两个方向合起来，做一轮以后再做多少轮也不变。见 [`closure`](Lean/FourteenDoubleControlRelation.lean#L45)、[`saturation`](Lean/FourteenDoubleControlRelation.lean#L48)。只在能找回自身的点集和能找回自身的标架集之间，这两步互为逆，见 [`inverse`](Lean/FourteenDoubleControlRelation.lean#L63)。这给“构造性一一对应”标出了两个集合的范围。

一串观测 $F_t$ 能找回 $S$ 的充要条件很具体。

* 每次都收下 $S$ 的全部点。
* 对每个 $x\notin S$，有一次把 $x$ 挡在外面。

见 [`sampling`](Lean/FourteenDoubleControlSelect.lean#L48)。交换先后次序、重复记录同一标架，取交的结果不变，见 [`order`](Lean/FourteenDoubleControlSelect.lean#L63)。若第二条对所有可用标架成立，选择公理允许为每个外点选取一架，见 [`precise`](Lean/FourteenDoubleControlSelect.lean#L17)、[`chosen`](Lean/FourteenDoubleControlSelect.lean#L33)。给每个外点选一个见证，并不自动给出以自然数编号、沿边可达的游走。

## 什么情况下能恢复全部信息

若图形已经由一些半平面取交给出，每个半平面用它的一条边界作一根轴，另一根轴平移到足以容纳全图。这样半平面交可改写成**相同目标标签的象限交**。有限个半平面只需有限次选择。见 [`from_walls`](Lean/FourteenRotatingFieldComplete.lean#L21)、[`recoverable`](Lean/FourteenRotatingFieldComplete.lean#L32)。若一个图形分出的每一块都能恢复，分别取交再取并就能复原原图，见 [`pieces`](Lean/FourteenRotatingFieldComplete.lean#L38)、[`grouped`](Lean/FourteenDoubleControlSelect.lean#L78)。

对实平面上非空有界集合，还能直接看出用尽全部标架时留下的集合恰好是**闭凸包**。每个闭象限都是闭凸的，必然留下闭凸包 $C$。任取 $x\notin C$，取 $C$ 中离 $x$ 最近的点 $p$。这个最小值存在，因为 $C$ 闭且有界。对任何 $y\in C$ 和 $0<t\le1$，点 $p+t(y-p)$ 也在 $C$。比较距离平方，得到

$$
2(p-x)\cdot(y-p)+t\|y-p\|^2\ge0.
$$

让 $t$ 趋于零，得到一个包含 $C$ 而排除 $x$ 的半平面。再补一根垂直轴，得到所需的象限。这个实平面的论证写在这里。Lean 直接处理按半平面给出的表示及其上下界，没有调用实分析库。

## 凹口里到底丢掉了什么

取 $S=([0,6]\times[0,2])\cup([0,2]\times[0,6])$。点 $P=(3,3)$ 在图形外，却是图上 $(6,0),(0,6)$ 的中点。任何收下两端的闭象限也收下中点。把 $P$ 添进原图，允许的整批标架一个也不变。这个结论对连续旋转也成立。整数坐标中任意保中点的读数见 [`forced`](Lean/FourteenRotatingFieldResult.lean#L27)，具体 L 形见 [`gap`](Lean/FourteenRotatingFieldResult.lean#L39)、[`loss`](Lean/FourteenRotatingFieldResult.lean#L46)。

初始五个方向给出 $0\le x,y\le6$ 以及 $x+y\le8$，留下的面积为 $36-8=28$。保留横条与竖条这两簇，各自还原，再取并，面积变成 $12+12-4=20$。互动图把重复的方块只分给横条，显示为 $12+8=20$。两簇始终使用同一个象限。

这个例子隔离了一个很小的差别。把点先并成一块再问哪些坐标能容纳它，与保留点簇的归属再分别问，给观察者的资料不同。即使允许任意多时刻，这个差别依然存在。

[跨时刻保留同一点](joint-hit.md) · [同时出现的整批图形](common-frame.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
