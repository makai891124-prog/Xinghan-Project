# 棱柱上的证明范围与复算

[手算](wheel.md) · [证明](wheel-proof.md) · [互动](wheel.html) · [程序](wheel.py) · [结果表](checks/wheel.json)

## 分清三种证据

第一层是写在纸上的几何。按顺序抽去横档，合并相应边，逆放并用镜像封口。需要[原点系数的几何说明](foam.md)和 [Khovanov–Robert 的多项式性定理](https://arxiv.org/pdf/1808.09662#page=13)。两块立方体、交替班和成对计数也在[书面推导](wheel-proof.md)中。

第二层是 Lean 4.37.1 可重放的有限域、点位、图上三岔口和普通整数递推。证明对任意圈长按结构归纳。三值转移只展开一列的局部代数，整体不调用构型清单。下列声明都在 `Xinghan.Marked.Wheel` 名下。

|要读哪一处|直接入口|
|---|---|
|任意列数的点数和原始系数|[Chain](../Lean/FifteenWheelChain.lean) 的 `peel_link` 到 [Trace](../Lean/FifteenWheelTrace.lean) 的 `closed_trace`|
|只在两圈放点的完整判据和统一构造|[Alternating](../Lean/FifteenWheelAlternating.lean) 的 `rises_iff` 与 [Recipe](../Lean/FifteenWheelRecipe.lean) 的 `success`、`criterion`|
|一条横档可以贡献什么|[Powers](../Lean/FifteenWheelPowers.lean) 的 `split_block` 和 [Step](../Lean/FifteenWheelStep.lean) 的 `rule`、`split_next`|
|能否走完，回来的条数|[Run](../Lean/FifteenWheelRun.lean) 的 `sweep`、[Return](../Lean/FifteenWheelReturn.lean) 的 `return_iff`|
|两路同时出现的充要条件|[Gap](../Lean/FifteenWheelGap.lean) 的 `two_steps`、`cancellation`|
|传入量的回返与全圈次数|[Circle](../Lean/FifteenWheelCircle.lean) 的 `fixed_count`、`charge`、`small_letters` 和 `exact_sub`|
|每列按上下分配的重数计入，准确扣除抵消|[Census](../Lean/FifteenWheelCensus.lean) 与 [Totals](../Lean/FifteenWheelTotals.lean) 的 `formula`、`six`|
|每条边的名字、端点和所有点的位置|[Graph](../Lean/FifteenWheelGraph.lean) 的 `check_prism`、[Place](../Lean/FifteenWheelPlace.lean) 的 `located`、`count_marks`|
|从逐点代入到本页的判据与存在性|[Collect](../Lean/FifteenWheelCollect.lean) 的 `on_bars`、`all_single` 和 [Physical](../Lean/FifteenWheelPhysical.lean) 的 `complete`、`marked_prism`、`all_sizes`|

`census` 使用每列合计 $d$ 个两圈点有 $d+1$ 种物理分法作为计数定义。`charge` 和 `small_letters` 表明可回返者必定符合总点数，且各列两圈合计和横档各自不超过二。`six` 只是把已证递推代入 6。`all_sizes` 对每个 $n\ge3$ 从 `List.range n` 出发，给出图、实边点表、求值 1 和合法边色存在。Lean 尚未形式化从球面嵌入到这组泡沫变量的全部几何，也未用这一路线证明一般四色定理。

第三层是独立实例复算。用 Python 3.10 或更新版在本目录运行。第一行直接给出例子。第二行核对所有测试。第三行另外禁用等标签结果复用。

```sh
python -B wheel.py
python -B check_wheel.py
python -B check_wheel.py --uncached
```

[核验器](check_wheel.py)的输入由 `dual(belts(n,1))` 产生。`film` 实际拆图，核对每个位置和独立盘。`raw` 用胞腔数和共享边相容记录重建每种可能的分式，`cleared` 在三不定元上清分母。这条对照路线会用到相容着色，选点和任意长度证明本身不需要它。

* 三到六棱柱共检查 114,105 种无序物理点表。默认先逐条核对两圈等标签，允许对 14,764 个合并后的点表复用清分母结果。`--uncached` 对 114,105 个地址表各自清分母。这两种模式均已运行。计数与每张图上的逐项读数都相符。
* 三到九棱柱另有 48,073 种成对选择，允许同一位置重复选。这组与上一组有重合。逐一比较两班判据与整数回返，三到六棱柱还对照投影求和。
* 三到十二棱柱比较双立方体与整个投影表。每个长度追加 128 份随机点表，固定伪随机种子。长例子直到 10,001 列只查显式放法和两种抵消，不对长例子列举全表或做胞腔复算。
* 互动材料在本地运行，无需联网。页面只提供 3 至 10 列。对三到六棱柱的全部物理点表，换过每一个起点，回返数未变。换一个圆点的位置不受这个结论保护。

在 `../Lean` 里从工程入口检查全部 Lean 声明。相关脚本会调用已安装的 Lean 工具链。核验不会向任何量子设备提交工作。

```sh
python -B verify.py --replay
```
