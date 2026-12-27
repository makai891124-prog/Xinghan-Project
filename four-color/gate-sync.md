# 换一套分组，第三个接点在哪里？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [每张面一个单位](unit-faces.md) · [多入口守恒](many-entrances.md) · [最短面表](minimal-surface.md) · [Lean 入口](Lean/Study.lean)

**同色的交接点各至多两个时，同一行的两种分组和整翻控制位后的两种分组，四次都选中同一张回应面。** 允许外邻点有任意多个，只数那些同时接触控制分量内外的点。见 [`mates.four_layers`](Lean/ThirteenBridgeUniform.lean#L75)。

称 $a$ 为交接点，当且仅当它在外侧自由 BC 分量 $J$ 外，有一个实际 BC 邻点在 $J$ 里，还有一个实际 BC 邻点在 $J$ 外。这样的点属于 AD。见 [`nearJ`](Lean/ThirteenBridgeGate.lean#L51) 和 [`gateJ`](Lean/ThirteenBridgeGate.lean#L54)。读出一份初色后，A、D 两批交接点各自计数，见 [`narrowGates`](Lean/ThirteenBridgeChange.lean#L72)。

## 一　先不选最短表，直接比较同一张图上的两条路

沿用大块四组双色路逐行取等的条件。加一条临时边 $ps$ 后，每一行四组双色层都连通且无圈。两种分组给 A、D 指定的配色如下。

| 分组 | A 的搭配色 | D 的搭配色 |
|---|---|---|
| 一 | B | C |
| 二 | C | B |

考虑两份初色 $\sigma,\tau$，允许它们取不同分组。先要求 $J$ 的全部外邻点在两行间颜色相同，见 [`agreeNear`](Lean/ThirteenBridgeChoose.lean#L74)。取两个外邻点 $a,b$。假设删去 $J$ 后，旧行能沿指定双色层从 $a$ 走到 $b$，新行不能，见 [`jump`](Lean/ThirteenBridgeJump.lean#L51)。因此两点不同，且初色同为某种 $L\in\{A,D\}$。

在新行把 $J$ 放回去，按新分组，$a,b$ 又能接通。**任取一条这样的路。** 记其使用的顶点全在 $M$ 中。每条路边的一端为 $L$，另一端是其搭配色。按这个 BC 端是否在 $J$ 中，将边分成内、外两类。

若在 $M$ 中找不到第三个 $L$ 点同时接触这两类边，那么任取的路都可以截出一条只走一类边的连接。证明沿走法归纳。再次碰到起点时，可以舍掉已走的前缀。已经抵达终点，就不必理会后续折返。在其余点，若要从内类转到外类或反过来，就已经找到了所需第三点。见 [`monochrome`](Lean/ThirteenBridgeEither.lean#L31)、[`band.covered`](Lean/ThirteenBridgeBand.lean#L50)、[`meet_third`](Lean/ThirteenBridgeMeet.lean#L31)。

## 二　为什么只走内类也走不通

只走外类，违反删去 $J$ 后两点分开的前提。只走内类，路上每个 BC 点都属于 $J$，每个 AD 点都是 $J$ 的外邻点。

以旧行作底，只调整一次 $J$ 的方向。使新行路上用到的 BC 颜色统一变为旧分组给 $L$ 指定的搭配色。因为同一自由位控制整个分量，所有相关点的要求一次同时满足，见 [`choose_control`](Lean/ThirteenBridgeChoose.lean#L51)。路上的 AD 点颜色不变。旧外路也保持原样。于是同一份实现、同一双色层中，内外两条路都连着 $a,b$。

从 $b$ 沿内路走到第一次触及 $a$，记最后一条边为 $ia$。把它删去。旧外路从 $a$ 到 $b$ 压根不经过 $i$，内路前缀又避开 $a$，两段连接后仍能从 $a$ 到 $i$。这违反那条边不可替代的条件，见 [`skip_path`](Lean/ThirteenBridgeNoTwo.lean#L33)、[`no_two_paths`](Lean/ThirteenBridgeNoTwo.lean#L42) 和 [`no_inner`](Lean/ThirteenBridgeMeet.lean#L47)。

所以在 $M$ 中一定有第三点 $z$，同为 $L$，接到 $J$ 内外各一个新行搭配色的点。见 [`jump.every`](Lean/ThirteenBridgeJump.lean#L63)。形式陈述量化的是**每一个允许走通的顶点集合**。可以取一条具体路的顶点集，得到在这个集合内的点和两条邻边。若同一条路绕行后折返，证明没有要求那两条边必须按指定时序连着走。

## 三　临时接根会不会多算交接点

第一、二节的路可以用临时边 $ps$。它的两端都在分量外。若某个交接点只有靠这条边才看见外侧搭配色，它只能是 $p$ 席，五圈边 $pq$ 就提供一个真实的外侧 BC 邻点。这个真实邻点的颜色可以与临时边另一端的颜色不同。见 [`exterior_gate`](Lean/ThirteenBridgeGate.lean#L65)。

旧外路两端不同，各自从路上取一条邻边，也都给出真实交接点。因此有 $a,b,z$ 三个不同的交接点，初色相同。见 [`jump.gates`](Lean/ThirteenBridgeJump.lean#L55)、[`jump.third`](Lean/ThirteenBridgeJump.lean#L76)。此结论没有面表长度或最短性条件。

## 四　用在实际三角面的配对上

再取[最短面表](minimal-surface.md)。若 $U=(u,a,d)$ 的旧搭档 $W=(w,e,b)$ 在新行新分组中被换掉，原来相通的 $a,b$ 和 $d,e$ 至少有一对在新分组中断开。否则原来的两个连通关系仍然给出一个实际回应，违反[唯一性](unit-faces.md)。见 [`mates.change`](Lean/ThirteenBridgeChange.lean#L61)。

由前三节，改配将迫使至少三个同色交接点。故当 A、D 两批各至多两个时，旧搭档在每一份外邻点颜色不变的实现里都保持不变。特别地，只翻 $J$ 时外邻点不变，换分组也不改变初色。这就是开头的四次同步。见 [`mates.stays`](Lean/ThirteenBridgeUniform.lean#L61)、[`agree_flip`](Lean/ThirteenBridgeUniform.lean#L71)、[`three_sync`](Lean/ThirteenBridgeResult.lean#L69)。

这给出一个能与时间记录结合的充分条件。还需核对两次实际观察选出的颜色、根以及方向。单独的空间配对并不包含这三项。一般三块与更多分组情形仍待证明。本篇用任意走法上的归纳、双色树和整数配对，不读入构形分类表。复核见[研究首页](README.md)。

后续已在三角形生成闭走的条件下，把四次同步推广到[所有行](all-rows.md)，并将第三点与两处接触放回[同一张面表](visible-paths.md)。
