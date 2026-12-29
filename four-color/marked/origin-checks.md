# 移动原点与双控制的复核

[实验 21](origin-walk.html) · [手算](origin-walk.md) · [证明](origin-proof.md) · [工程入口](README.md)

## Lean 从哪里读起

新增 23 个模块，130 条定理和辅助引理，位于 `Xinghan.Marked.Moving`。它们引用了前一题的[上游证明和许可](tours-checks.md)。对无限类型按连通性选基点时用经典选择。四个域元素、两种真假、三个面角及固定小例的计算用于恒等式与见证，未按平面构型分类。没有在这些证明里引用四色定理的既有完整证明。

|要检查的推理|主要入口|
|---|---|
|闭路允许重复点和重复边|[Route](../Lean/FifteenOriginRoute.lean)、[Close](../Lean/FifteenOriginClose.lean) 的 `orientation`|
|二次式的极化，沿每圈消掉端点项|[Bits](../Lean/FifteenOriginBits.lean) 的 `polar` 与 `circuit_eq`|
|一侧加一，得到至多四色|[Repair](../Lean/FifteenOriginRepair.lean)、[Target](../Lean/FifteenOriginTarget.lean)、[Equivalence](../Lean/FifteenOriginEquivalence.lean) 的 `four_iff_area`|
|同一步共用新名字，长平方模四，独立改两端会失效|[Gauge](../Lean/FifteenOriginGauge.lean)、[Metric](../Lean/FifteenOriginMetric.lean)、[Criterion](../Lean/FifteenOriginCriterion.lean)、[Edges](../Lean/FifteenOriginEdges.lean)|
|原工程的有限支撑、平面性、五邻点和相邻两零|[Bridge](../Lean/FifteenOriginBridge.lean) 的 `bridge`、`sign_bridge` 与 `wheel`|
|三角形传播及其限制|[Tri](../Lean/FifteenOriginTri.lean) 的 `network`|
|首尾闭合仍会出错，如何恢复有向面积|[Prefix](../Lean/FifteenOriginPrefix.lean) 的 `closed_bad`、[Motion](../Lean/FifteenOriginMotion.lean) 的 `sweep_eq`|
|多份时间记录共用一张表|[Chains](../Lean/FifteenOriginChains.lean)、[Join](../Lean/FifteenOriginJoin.lean)、[Double](../Lean/FifteenOriginDouble.lean) 的 `two_controls` 与 `by_tapes`|
|逐步更换整数原点与直角旋转，两个四边形和半格三角形|[Axes](../Lean/FifteenOriginAxes.lean) 的 `arbitrary_tour`、`no_direction`、`two_areas`、`reset_loses`|
|任意奇偶标号保留严格三点转向|[Size](../Lean/FifteenOriginSize.lean)、[Shape](../Lean/FifteenOriginShape.lean)、[Cross](../Lean/FifteenOriginCross.lean)、[Lift](../Lean/FifteenOriginLift.lean) 的 `any_label` 与 `shaped`|
|接回非零圆点标记|[Mark](../Lean/FifteenOriginMark.lean) 的 `dots_from_odd`、`odd_iff`、`tapes_iff` 与 `goal_eq`|

## 三角面如何接到圆点

拿一张三角面表，把每个面变成一个三岔口，两个面共用一边就共用一个边名。`OddTriangles` 要求给定面表的每个面的二倍有向面积为奇数。它迫使每面的三个顶点各有不同的奇偶标签。沿边取标签差，恰得三个不同非零方向。`by_triangle` 接到[既有的对偶边名](../Lean/FifteenDual.lean)。`dots_from_odd` 随后使用[有限备选标记程序](../Lean/FifteenSearch.lean)的正确性，推出程序返回一份标记并且 $Z=1$。这保证存在一份具体可验的输出，未给出一般多项式时间界。

从标记往回推需要 `Supports`、`validFaces` 和 `Gauge.exact_table`。最后一项表达已有的面表拼接条件，不能直接对任意抽取的三角形清单省去。`goal_eq` 对接的是工程里 `Completion.scene` 的封口目标。所有这些都是条件定理或等价定理。它们没有证明每个平面输入都有奇面积位置表。

这里的 $Z$ 是 [Khovanov–Robert 环带乘积](https://arxiv.org/pdf/1808.09662#page=13) 在保留第三参数并代入 1 后的读数，具体记号见[本组的求值说明](README.md)。有顶点的同类乘积在三个参数全为零处为零，见[原点核对](../Lean/FifteenOrigin.lean)。此处没有把它当成[另行封口的度零泡沫](foam.md)，没有得到那些泡沫的任意图非零性，也没有推出瞬子同调的维数等式。

## 程序与测试

在本目录执行，第一条只需 Python 3.10+ 标准库。其余需要 Lean 4.37.1、Lake 与 leanchecker。

```sh
python -B -X utf8 check_origin_walk.py
cd ../Lean
python -B -X utf8 verify.py --replay
```

- [origin_walk.py](origin_walk.py) 的 `test(n,records)` 以 0 起的顶点号读取任意条记录。先沿生成森林拼位置，再调用 [align](tours.py) 检查同名边能否恰好成为割。若是，`labels` 给出逐顶点标签。位置以每个连通分支的根为原点。若否，`cycle` 按顺序列出经过的记录序号，序号从 1 起，负号表示倒走。把它交回 `walk`，可复核位移不为零，或者位移为零而面积与步数异奇偶。检查对象是输入的所有记录。若另有目标图，应另行确认记录不漏边。
- [check_origin_walk.py](check_origin_walk.py) 对四个顶点的 64 张简单图、每张图的 256 张临时标签表，与直接列举开关对照。16,384 例里 12,056 例通过，4,328 例返回面积冲突。此处列举仅做回归测试。
- 种子 27863 生成 1,200 条允许折返与重复地点的路线，共 30,727 步，含负坐标和大整数。先检查正确读数，再打乱记录，有 400 条还把某一步的局部横坐标加 2。400 条均有非零位移冲突。余下的 800 条中，644 条给出面积冲突，156 条直接交回合法标签。另检验了 79,086 个原本非共线的三点组在嵌入任意两位名字后的转向。
- 在完全四点图的 256 种两位标签中，24 种使全部四个三角形二倍面积为奇数。在按字典序排列的六条边上取差，得到对偶图全部 6 种 Tait 标号。另由 [probe](probe.py) 独立选择点数 `(1,2,0,0,0,0)`，再以这六种标号直接求值复核为 1。这个多项式选点程序与 Lean 的 `build` 是两种实现，未要求输出同一份点表。
- [实验 21](origin-walk.html) 的五题都是单圈，页面不需联网。统一翻号只改变图上的名字，保留原位置、局部读数和面积项。故意多记两格时不再尝试用错误记录着色。
