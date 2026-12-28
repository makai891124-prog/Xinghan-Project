# 五圈连续三席，各自必须有四种分组

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [五轮归约](real-reduction.md) · [起读换色](three-views.md) · [十四步](fourteen-clock.md) · [错开两步](two-windows.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

**在[同表五轮场景](real-reduction.md)中，如果没有双重复用，那么五圈上有连续三个物理位置，各自至少有四种 AD／BC 分组。** 对这三席中的每一席，任意指定一份符合编码的参考行，另有三份同边界实现使四行两两在表内的非五圈顶点上有分组差异。见 [`consecutive`](Lean/ThirteenNeighborResult.lean#L55)。

[`four_iff_rich`](Lean/ThirteenNeighborResult.lean#L68) 把一般四色目标等价归约到具有这三席的场景都有出口。后一命题尚未证明。这四种分组指同一席上整张第一位函数有四种取值，不是四个颜色的意思。

## 一　若相邻两步都只有三块

先按换色次序，连续两次起读分别记为左、右。由[单行传递](three-views.md)各选出一对大块实现，左为 $d,e$，右为 $u,w$。同一对中的 D 点集相等。记一步为 $T$，五步为 $F$。背景取色的处理见 [`hop`](Lean/ThirteenFlightsHop.lean#L33) 和 [`inside`](Lean/ThirteenFlightsHop.lean#L36)。在支撑内这两种一步记法相同。

$Td,Te$ 在右边各自独占一个分组，所以都避开 $u,w$。由三块比例，右边除了 $Td,Te$ 之外恰好只有 $u,w$。因此左边任何不同于 $d,e$ 的行，走一步后只能是 $u,w$ 中的一份。见 [`two.to_right`](Lean/ThirteenNeighborPair.lean#L41)。这已经把左边也限制到至多四份，因为一步单射。

## 二　为什么左边另外两行必然存在

在第一、第二席的公共邻点中固定一个 $i$。其存在性由边界消去律给出。$i$ 在第 0、5 帧都只能是 C 或 D。第 2 帧两席是 D、A，所以 $i$ 是 B 或 C。第 3 帧两席是 B、A，所以 $i$ 是 C 或 D。

* 第 0 帧是 D 时，第 2 帧是 C，第 3 帧只能是 D，第 5 帧为 C。
* 第 0 帧是 C 时，第 2 帧只能是 B，第 3 帧为 C，第 5 帧只能是 D。

所以每走五步，同一个点 $i$ 的第一位都取反。见 [`shift_site`](Lean/ThirteenFlightsSite.lean#L38)、[`lap_bit`](Lean/ThirteenFlightsLap.lean#L56)。

$d,e$ 在这个点的第一位相同。$Fd,Fe$ 都在另一侧，又因五步单射而不同，故恰好占满另外两行。只要任一合法行在 $i$ 的第一位与 $d$ 相同，它在**全图**的分组就与 $d$ 相同。这个从一点到全图的推断只在上述两对行和容量证明下成立，见 [`two.left_mask`](Lean/ThirteenNeighborReturn.lean#L36)。

## 三　用同一份实现穿过两个窗口

取 $\beta=Fd$。左边四次五步读数的去向为

| 从 $\beta$ 计步 | 0 | 5 | 10 | 15 |
|---|---|---|---|---|
| 所在两行 | $Fd,Fe$ | $d,e$ | $Fd,Fe$ | $d,e$ |

没有指定每个格子里究竟是哪一行。于是第 5 和第 15 帧的分组相同。把第 0、第 10 帧分别再走一步，它们都在右边的 $u,w$ 中，故第 1 和第 11 帧 D 点集相同。

现在从第 1 帧重新编号。得到恰好十五帧，其中 $D_0=D_{10}$ 且 $M_4=M_{14}$。这正是[十四步边权](fourteen-clock.md)排除的组合。见 [`two.clash`](Lean/ThirteenNeighborClash.lean#L36) 和 [`two.impossible`](Lean/ThirteenNeighborClash.lean#L59)。没有假设四次五步以后整张着色复原。也没有把不同实现各自的一段历史任意拼接。

## 四　两种次序怎样换算

[`one_in_two`](Lean/ThirteenNeighborWindow.lean#L39) 证明，连续两次实际起读至少一次有四种分组。在同表五轮的五个物理位置上，[`visible_twice`](Lean/ThirteenNeighborWindow.lean#L58) 把它写成 $P(i)\lor P(i+3)$，下标取模五，$P$ 还包括每一对差异的表内见证。

若任一席 $i$ 未达四种，则 $i+2,i+3$ 均达四种。对 $i+1$ 使用同一命题，$i+1,i+4$ 中至少一席也达四种。所以沿物理五圈出现连续三席。若每一席都达四种，结论也成立。见 [`three_seats`](Lean/ThirteenNeighborResult.lean#L40)。

新的 [`rich_exit`](Lean/ThirteenNeighborResult.lean#L65) 尚未回答这三席能否共同迫使一次双重复用。尤其不能把每一席上任取的四份实现视为另外两席所选实现的真实换色像。能够跨位置比较的是已证明的传递、容量和同一条轨道的读数。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)

[后续推导](four-seats.md)用同一个角跨实现的读数，把连续三席推进到连续四席，并且排除了两处同时出现半数块。
