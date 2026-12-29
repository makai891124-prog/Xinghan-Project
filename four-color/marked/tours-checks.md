# 从三处旧证明到同一张网

[初读](tours.md) · [定理](tours-proof.md) · [互动](tours.html) · [全部八套原始数据](checks/tours.json)

## 来源

所用版本均有 MIT 许可。四个 Lean 文件各自保留上游地址、截取行范围和完整版权、许可文字。截取段之外增加模块及命名空间包装。重新编译的范围是列出的代码。

- [das-distinction-foundations](https://github.com/makai891124-prog/das-distinction-foundations/blob/83dc66f68072ac3293dd6c72ab621de7d8373044/lean/DistinctionCore.lean) 的源文件 Git 对象号为 `7588e412e953f0bae293b54f264f53fcdcba8d31`，取 第 23 至 27 行 到 [Dist](../Lean/FifteenDASDist.lean)，第 31 至 75 行 到 [DistOps](../Lean/FifteenDASDistOps.lean)。
- [das-mobius-forcing-confinement](https://github.com/makai891124-prog/das-mobius-forcing-confinement/blob/f4c521d729116766c60d1c4bafe41a51141a6493/lean/MobiusFrameAndForcing.lean) 的源文件 Git 对象号为 `c5f9f6b89bdc91c799725ef9d58ee97689405f99`，取 第 23 至 56 行和第 130 至 245 行和第 276 至 312 行 到 [Mobius](../Lean/FifteenDASMobius.lean)。
- [das-unified-ql-agi](https://github.com/makai891124-prog/das-unified-ql-agi/blob/1448992b0c0e0465dedb5d41799966252a474a7c/lean/EvolutionGovernanceNoGo.lean) 的源文件 Git 对象号为 `e38c27156ba289c384e24d42056a19ed4a442dfa`，取 第 46 至 64 行和第 128 至 140 行 到 [Gate](../Lean/FifteenDASGate.lean)。

双覆盖、符号乘法和外部条件各自都有具体使用位置。前两个接口在 [Origin](../Lean/FifteenCompassOrigin.lean)、[Tours](../Lean/FifteenCompassTours.lean) 和 [Repeat](../Lean/FifteenCompassRepeat.lean) 相接。第三个接口在 [Review](../Lean/FifteenCompassReview.lean) 中，用参考表重新检查公开的两类任务。调用方负责独立提供真实输入与外部评分。验收器没有证明所有可能的数据提供者都诚实，也没有更新模型参数。

## Lean 4 核验

本次引入 4 个 `FifteenDAS` 模块中的 25 条上游声明，另外 22 个 `FifteenCompass` 模块有 135 条定理及辅助引理。所有声明列入[索引](../checks/proofs.tsv)和[公理依赖](../checks/axioms.tsv)。使用 Lean 4.37.1，未增加自定义公理。

|核验范围|主要入口|
|---|---|
|从二元位到符号、全部闭路、单个基点|[spin_int、frame_test](../Lean/FifteenCompassOrigin.lean) · [enough、all_iff](../Lean/FifteenCompassTours.lean)|
|平移、最短分解和整表差距|[plane_shift、area_sum](../Lean/FifteenCompassArea.lean) · [cycle_least、independent、gap](../Lean/FifteenCompassBudget.lean)|
|只允许部分连线、相容性和未定答案|[unique](../Lean/FifteenCompassPath.lean) · [feasible](../Lean/FifteenCompassForest.lean) · [one_future、ambiguous、clash](../Lean/FifteenCompassChoice.lean) · [restricted、simultaneous](../Lean/FifteenCompassDifference.lean)|
|双覆盖与共用同名位置|[unwound、common_laps、same_site、cannot_share](../Lean/FifteenCompassRepeat.lean)|
|上题两表的反向回返与两种验收任务|[opposite、distinct_frames](../Lean/FifteenCompassPanel.lean) · [approved、refuse](../Lean/FifteenCompassReview.lean) · [each_one、red_light、green_light](../Lean/FifteenCompassOutcome.lean)|
|实边 8、11、23 的三位要求|[direct](../Lean/FifteenCompassExhibit.lean) · [八份数据](../Lean/FifteenCompassAtlas.lean) · [realize_ok、full_range、has_mark](../Lean/FifteenCompassComplete.lean)|
|三角回返的一位、两次可行、一次不够|[one_bit、loop_data](../Lean/FifteenCompassParity.lean) · [two_actual、quiet](../Lean/FifteenCompassLocate.lean) · [too_soon、cannot_win、no_decision](../Lean/FifteenCompassSharp.lean)|
|整数面积与最少平面数|[shoelace](../Lean/FifteenCompassLattice.lean) · [closed_shift](../Lean/FifteenCompassTranslate.lean) · [int_history](../Lean/FifteenCompassHistory.lean) · [minimum_area、minimum_lights、local_origin、unit_triangle](../Lean/FifteenCompassPlanes.lean)|

`full_range` 对三位目标逐一返回存在见证，每份见证都用原始系数和固定边界端口检查。它不对平面三价网分类。`has_mark` 把任一给出 1 的实际位置接回度零读数和这张网的合法标号。`AreaCorrect` 一类命题的比较对象为整坐标平面上的行列式奇偶和，最小性覆盖这个表示族。

## 独立复算

在本目录运行。前两行只需要 Python 3.10+ 标准库。

```sh
python -B -X utf8 check_exchange.py --full
python -B -X utf8 check_tours.py
cd ../Lean
python -B -X utf8 verify.py --replay
```

1. [check_tours.py](check_tours.py) 复用[前一题的原图与几何核验](check_exchange.py)，固定三条实边，逐步检查每条横档在当前图上能拆。以 A、B、C 命名三条实边直接连接的起始盘，余下三盘按生成顺序记成 X、Y、Z。两组不同拆法中的 X、Y、Z 允许属于不同的内部薄片。`checks/tours.json` 的 `order` 是横档次序，`prefix` 是压缩系数计算时优先处理的两个空盘编号，两者分别描述不同的操作。
2. 从实际横档次序生成八行因子与 24 条实边的名字。逐项核对 Lean 字面数据、行号对动态规划的预测与全整数取法计数。随后用 [check_moments](check_moments.py) 从三色薄片和双色闭曲面另算 480 份相容记录，检查所有 24 个点表的通分结果。单独这一步用颜色枚举做对照。选择点位不接收合法着色作为输入。球面嵌入和几何到代数的翻译另见[书面说明](foam.md)。
3. [tours.py](tours.py) 在有限输入上给出标定、未决位置或负闭路。对 1 到 8 个位置各产生 160 组符号方程，固定种子 824121。与全部逐点翻转对照。573 组不相容，逐组核验冲突确实闭合且积为负。其余输入中 2,279 对相对标定被锁定，3,308 对仍有两种可能。并测试 10,240 条允许重复位置的闭路、不同起点下的最少项数与选点的直接询问上界。数据只是程序回归测试。
4. 互动页不需要网络。给负号时首局固定为乙，其他局从相应的候选中改选。程序始终先决定真实记录再接受直接询问。页面上可以查阅任意候选，但不会提示选中了哪一份。直接读数、局部换号与查看候选是彼此分开的操作。
