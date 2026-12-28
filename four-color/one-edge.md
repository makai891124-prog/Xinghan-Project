# 把点上的位也拿掉，每张面只挑一条边

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [两份一位报告](two-readings.md) · [精确补全](mark-lift.md) · [检验区域](sign-regions.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

现在只保留原图的点、边、三角面之间的相接关系。给内边作标记，再给面挑边。这两步能不能一起做？

## 一　两张表都在边上

先指定五圈的一个位置 $i$。挨着它的两条圈边留作输入。在删点圆盘上寻找两份边表。

- **标记表** $T$。只用内边，每个内点接到的标记边数与其度数同奇偶。
- **零边表** $Z$。每张面恰好挑一条边，内边的两侧必须一起挑或一起不挑。五圈恰好挑除两个输入以外的三条边。

最后要求 $T\subseteq Z$。就这一个包含关系，把两张表连起来。

对固定的 $T,i$，这与存在一份只在圈点 $i$ 第一位为一、同时精确给出 $T$ 的着色等价，见 [`witness`](Lean/FourteenSlotsFill.lean#L93)。允许自行选择 $T,i$，就等价于原图可四色，见 [`exact`](Lean/FourteenSlotsFill.lean#L104)。再对一般归约场景全称量化是 [`four_iff_pairs`](Lean/FourteenSlotsResult.lean#L80)。

## 二　从边回到点

若已知第一位，每个同位边都挑上。每张面有两值，必有唯一一条同位边。反过来，给挑上的边写零，没挑的写一，两个方向都写同一个数。正反相加为偶，每张面的三项和恰为二。用[模二积分](local-integrals.md)恢复第一位，使零边恰是同位边，见 [`lift`](Lean/FourteenSlotsChoice.lean#L83)。

沿圈只有挨着 $i$ 的两处变位，所以圈上其余四点同值，$i$ 独取另一值。必要时把第一位整体颠倒。每张面有两值，且每条标记边都已被选为零边，故可以[精确还原](mark-lift.md)。见 [`normalize`](Lean/FourteenSlotsChoice.lean#L101)、[`raw`](Lean/FourteenSlotsFill.lean#L82)。

## 三　为什么固定标记后只剩二分配对

标记满足奇偶，可把面分成正、负两侧。每条已标记的内边先把它两侧的面配起来。除两输入外的三条圈边，各自占用它所贴的一张面。若有面被重复占用，立即失败。

删去已占用的面。剩余内边只可能连接异号面。同号的两侧早被标记占用，见 [`bipartite`](Lean/FourteenSlotsResult.lean#L62) 和 [`only_one`](Lean/FourteenSlotsResult.lean#L67)。每张剩余的面需要与一个邻面配对，恰好一次。这是二分图上的完美匹配问题。这段解释对应上面的逐面选择，Lean 以原表中的边来记录选择，未把一个外部匹配算法当作证明。

下一篇给出只以整数相加表述的等价条件。它可以直接回答给定的标记能不能补，不必先运行配对过程。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
