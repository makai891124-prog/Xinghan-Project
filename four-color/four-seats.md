# 同一张五轮上，至多一席能出现半数块

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [分组增长](block-growth.md) · [六个起点](six-starts.md) · [同表五轮](real-reduction.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

**把分组数限制撤掉。** 在一张有向面表对应的平面五轮中，反设没有双重复用。任取一个起读位置，若有一块占同边界实现的一半，其余四个起读位置的每一块都严格小于各自总数的一半。见 [`single_half`](Lean/ThirteenGateClockResult.lean#L74)。无须先把四个位置的总行数认作相同，也允许各自选取参考背景。

**放回一般四色目标。** 在[同表五轮场景](real-reduction.md)中，沿物理五圈有连续四席，每席至少有四种在表内可区分的第一位分组，每块严格少于一半。见 [`four_seats`](Lean/ThirteenFourSeatsResult.lean#L56)。[`four_iff_wide`](Lean/ThirteenFourSeatsResult.lean#L70) 证明一般四色目标等价于所有这样的场景都有双重复用。**后一命题仍未证明。**

## 一　半数等号使一个点决定整张分组

在起读位置的第一席与第二席之间选一处公共邻点 $i$，其存在性来自面表的边界消去律。每走五步，$i$ 的第一位必取反，见[连续三席](three-seats.md)。同一读数的一批不同实现，连同其五步像，彼此没有重复，所以这批至多占一半。

若一块已占一半，就没有空间再收下一份在 $i$ 处同读数、整张分组却不同的实现。用 [`half_fixed`](Lean/ThirteenGateClockHalf.lean#L52) 得到这个结论。把支撑内颜色照抄到同一背景后，[`half_gate`](Lean/ThirteenGateClockHalf.lean#L70) 允许比较原先支撑外背景不同的两份实现。

下面只用这个条件。存在一个公共邻点 $i$ 和一个布尔值 $b$，任何两份实现只要在 $i$ 读 $b$，就有相同的支撑内分组。我们称它为一点决定条件。若一份实现读中 $b$，它十步后仍读 $b$，所以有分组回返。若没有读中，五步后就会读中。每条轨道在该起点及其后五步至少有一次十步回返。见 [`gate.gains`](Lean/ThirteenGateClockGate.lean#L70)、[`gate.later`](Lean/ThirteenGateClockGate.lean#L80)、[`always_one`](Lean/ThirteenGateClockNeighbor.lean#L52)。

## 二　两个起读位置怎样互相约束

按换色顺序计步。若位置相隔一或四步，后一处在第 $n$ 或 $n+5$ 步回返，前一处在第 0 或 5 步、第 5 或 10 步回返。必有一对间距一或四，与[六个起点定理](six-starts.md)矛盾。见 [`neighbor`](Lean/ThirteenGateClockNeighbor.lean#L60)。

若位置相隔三步，记两处读中指定值的分组为 $P,Q$。先从 $P$ 中任意一行出发。

* 第 0 步读中，所以第 10 步也读中，且第 10 步又开始一次十步分组回返。
* 若第 3 步没有读中第二处指定值，便在第 8 步回返。它离第 10 步只有两步，矛盾。
* 所以 $P$ 的每一行在第 3 步都落入 $Q$，见 [`gate.third`](Lean/ThirteenGateClockThree.lean#L59) 和 [`gate.forth_rows`](Lean/ThirteenGateClockRows.lean#L78)。又有 $T^{10}P\subseteq P$，由[增长定理](block-growth.md)知 $|P|<|Q|$。

现在从 $Q$ 的**任意**一行出发。它已经是回返起点，再走两步来到第一处，此时不能读中，否则间距仅二。再走五步就会读中。因此七步将整个 $Q$ 单射送进 $P$。这同严格增长矛盾，见 [`gate.back`](Lean/ThirteenGateClockThree.lean#L72)、[`gate.back_rows`](Lean/ThirteenGateClockClash.lean#L54) 和 [`gate.clash`](Lean/ThirteenGateClockClash.lean#L67)。相隔两步时对调两处即可，因为一轮恰有五步。

## 三　把四席落在原来的地图上

若同一位置只有三块，公共邻点只能给出两个第一位值，必有两块在此同读数。三块权重定理说明第三块恰占一半，故满足一点决定条件。见 [`trio_locked`](Lean/ThirteenFourSeatsTrio.lean#L67)。不足三块的情况已有[两块定理](two-halvings.md)。所以没有一点决定条件的每个位置都有至少四块，见 [`fourth`](Lean/ThirteenFourSeatsTrio.lean#L77)。

换色每次沿物理五圈前进三席。换色次序中相隔 2、4、1、3 步，正好依次对应物理五圈接下来的四个位置，见 [`offsets`](Lean/ThirteenFourSeatsSeats.lean#L66)。若有一个位置满足一点决定条件，其余四席都不满足。若没有，则任意连续四席都可取。任意参考行均可选另外三行，四行间的六对差异都能在表内非五圈顶点上见证。允许多对共用同一个见证顶点。

这一步也给出一条新的问题。若四处都把实现分成许多小块，哪些整批的共同读数还能迫使分组保持，哪些读数只能跟踪其中一部分行？

[下一篇回到观察者](frame-fields.md)，把每份具体实现改写成三角面的正负读数，比较三份记录怎样在同一个内点发生作用。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
