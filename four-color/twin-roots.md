# 两条根路在同一份实现里指向同一个 A

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [三点联合表](three-readings.md) · [四步复原](four-beats.md) · [六种双色路](six-paths.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

假定整盘无出口，取一个非空五位组。设 $x$ 是交替点，$y,z$ 互相相邻并且同为 $x$ 的三层邻点。取它们相邻的两个时间缺口 $i,i+2$，在中间层 $i+1$ 用当时的相对五圈

$$
Y_0,Y_1,Y_2,Y_3,Y_4\quad\longleftrightarrow\quad A,B,A,C,D.
$$

把两份报告写为 $p,q$，故 $p=0$ 的区域使用 $AC$，$q=0$ 的区域使用 $AD$。定义“同抵 $u$”为 $y$ 有一条 $AC$ 路到 $u$，同时 $z$ 有一条 $AD$ 路到 $u$。

**每份实现都恰有下表中的一个共同 A 根。**

| 中间层 $(x,y,z)$ | 同抵 $Y_2$ | 同抵 $Y_0$ |
|---|---|---|
| $(C,A,D)$ | 是 | 否 |
| $(D,C,A)$ | 否 | 是 |

两行都出现，各占一半。[在互动页并排比较](root-pair.html)两份实现。见 [`joined`](Lean/FourteenTwinAnchorJoin.lean#L59)、[`unique`](Lean/FourteenTwinAnchorResult.lean#L34) 和 [`both`](Lean/FourteenTwinAnchorResult.lean#L49)。这是同一份着色中两种路的共同终点。不同着色可以沿完全不同的路走。

## 一　沿时间正向追第一行

设中间层是 $(C,A,D)$。点 $x$ 第一位为零。按[交替点的根路限制](four-beats.md)，它在 $p=0$ 中能到 $Y_2$ 或 $Y_3$，后一种情形再走一条圈边也到 $Y_2$。$y$ 同样在 $p=0$，与 $x$ 相邻，所以 $y$ 也接到 $Y_2$。

还缺另一条路。按指定交接，从第 $i+1$ 层的 $p,q$ 走到第 $i$ 层的 $q,r$。恰在 $q=0$ 中能接到 $Y_2$ 的分量上，$r$ 保留 $p$ 的原值。见 [`motion`](Lean/FourteenTwinAnchorMotion.lean#L50)。

现在 $y=A$，所以 $p(y)=q(y)=0$。第 $i$ 层是 $y$ 自己的缺口，它在那里只能用 $A,B$，故 $r(y)=q(y)=0$。这就识别出 $y$ 在 $q=0$ 中也能接到 $Y_2$。再沿 $yz$ 接上 $z=D$，得到第二条路。见 [`first_link`](Lean/FourteenTwinAnchorMotion.lean#L58)。

## 二　沿时间另一侧追第二行

设中间层是 $(D,C,A)$。此时 $x$ 的第二位为零，有 $q=0$ 的路到 $Y_0$ 或其相邻的 $Y_4$，因此 $z=A$ 也能在该区域接到 $Y_0$。见 [`at_zero`](Lean/FourteenTwinAnchorJoin.lean#L47)。

从第 $i+2$ 层取一份以 $p$ 为第二份报告的实际着色，写成 $r,p$。这种前驱的存在来自[同一份报告的计数交接](four-beats.md)。它按指定交接得到的中间层可能与原实现不同。但两份中间层共享 $p$，在 $x$ 的 $CD$ 两色中第一位已确定颜色，所以三点读数全都相同。这是回推时不能跳过的一步。

在第 $i+2$ 层，$z$ 处在自己的缺口，故 $r(z)=p(z)=0$。交接后 $z=A$，原值保留。于是 $z$ 的 $p=0$ 分量接到上一层的第 2 席。那个物理位置正是现在的第 0 席。再沿 $zy$ 接上 $y=C$。见 [`second_link`](Lean/FourteenTwinAnchorMotion.lean#L68)。

## 三　谁排除了另一个共同根

第一行若同时同抵 $Y_0$，经 $xy$ 就让 $x$ 在 $p=0$ 中接到了被排除的 $Y_0$。第二行若同时同抵 $Y_2$，经 $xz$ 就让 $x$ 在 $q=0$ 中接到了被排除的 $Y_2$。这里用到交替点原先的[零区禁入结论](four-beats.md)。所有路径都在原图的同一份实现中，没有拼接两份实现的边。

这使中间层的一位方向具有可检验的空间含义。它精确选定了两张投影下的共同根。接下来再看[相邻时刻的七个确定读数](seven-fixed.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
