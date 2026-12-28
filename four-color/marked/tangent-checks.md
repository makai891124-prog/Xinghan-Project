# 五点读表怎样复核

[入门](tangent.md) · [互动](tangent.html) · [证明](tangent-proof.md) · [核验脚本](check_tangent.py) · [归档数据](checks/tangent.json)

在本目录运行。Python 3.11 或以上，标准库，离线。

```sh
python -B tangent.py --left S --word 010 --limit 5
python -B tangent.py --left C --word 010 --limit 4
python -B tangent.py --left D --word 010 --limit 5
python -B check_tangent.py
```

第一行的三问依次得到 $s^3+p,s^3,s^3+p$。D 选 `--limit 4` 且中间有段时，程序按定理拒绝猜测。`lab` 只给提问函数。`solve` 得到的是段数、点数上限和这个函数。`pick` 按条件和选一组自由坐标。`color` 组装边色并检查顶点。

程序以整数的最低位、次低位、第三位依次存 $s^3,sd,p$ 系数，**阅读时按这个次序**。例如 $s^3$ 一项在读表页显示 100，整数为 1。四点时低两位表示 $s^2,d$。原点值只有两点时可能为 1。`--write` 会覆盖验证数据，日常复核不用添加。

## 与求和公式独立的对照

- 小样例取 $m=0,1,2,3,4$、三个左端、所有中段选择，共 93 份记录。以实际缝合的盘为对象，迭代传播三色互异约束，重新数每一对颜色对应的胞腔。逐份与以前的递归方法比较**所有边色列及三项半欧拉数的多重集**。
- 两种上限都调用，含应拒绝的情形。共 684 次答复。另一组固定开关序列取 $m=17,76,300$，三类左端共九份，2,367 次答复。长例使用迭代传播，避免深链超出解释器的递归层数。两组都在三个独立形式变量上先通分，再与各个可能的基底组合比对。核对返回配色属于同一份真实记录所容许的相容配色。
- 另取一段中间接头的整张网。固定左端，翻动这一个开关。把 84 个实边位置按在**翻动前后每一份内部赋值**上的完整颜色列分组，D、C、S 依次有 20、18、22 类。按 0 至 5 个标记允许重复，比较每一类位置多重集在开关前后的两个完整式子，共 167,509 对代表。通分后总次数固定，按两个指数存系数，第三个指数由总次数恢复。按确定的间隔用三指数法复查。每类有 $b$ 条边、取 $r$ 次，实际重数为 $\binom{b+r-1}{r}$。各类相乘再加，核对覆盖 $\binom{83+j}{j}$ 种 $j$ 点实边多重集。此处报告的实边数用重数展开。

|固定左端|0 至 3 点读数有变化|4 点有变化，共 2,225,895 种|5 点有变化，共 39,175,752 种|
|---|---:|---:|---:|
|D|0|0|621,768|
|C|0|22,080|974,416|
|S|0|22,448|1,154,336|

这些对照用于检测实现错误。按点数和位置全称成立的原因在[证明](tangent-proof.md)，不由上述有限吻合外推。

## 形式化到哪里

在 `four-color/Lean` 中可用 `python -B verify.py --replay` 复核主工程。`FifteenJet` 的 14 个模块共有 109 条定理和辅助引理。

|层次|Lean 中的入口|核对的内容|
|---|---|---|
|域与数对|[Ring](../Lean/FifteenJetRing.lean)、[Linear](../Lean/FifteenJetLinear.lean)、[Measure](../Lean/FifteenJetMeasure.lean)|一阶乘法、三根、逐轴加法、权和与两端实边值|
|沉默条件|[Dark](../Lean/FifteenJetDark.lean)、[Shift](../Lean/FifteenJetShift.lean)、[Response](../Lean/FifteenJetResponse.lean)|从两张小轴表推广到所有位置，证明 D 的四点中心系数固定|
|完整答复|[Marks](../Lean/FifteenJetMarks.lean)、[Spectra](../Lean/FifteenJetSpectra.lean)、[Decode](../Lean/FifteenJetDecode.lean)|按下标求子表和，低层数据只剩一位，实际提问能读回|
|最少问数|[Count](../Lean/FifteenJetCount.lean)、[Optimal](../Lean/FifteenJetOptimal.lean)|任意适应式树下界、预排上界、问再多也不够的情形及零段边界|
|配色|[Pick](../Lean/FifteenJetPick.lean)、[Nets](../Lean/FifteenJetNets.lean)、[Color](../Lean/FifteenJetColor.lean)|由非零和选坐标，三个块的顶点与三臂对齐，相容配色和认回历史的决策树等价|

这部分以[给定消元表](../Lean/FifteenReachMask.lean)和三个系数的子表和为计算模型。将该模型与 KR 几何有理式相接的齐次性、分母、平移和变分推导仍是书面论证。脚本逐项检查 Lean 的三张星表与基础图、条件和所选坐标与 Python 的一致性。没有把任意平面嵌入或整部 KR 理论计入已形式化范围。

[互动文件](tangent.html)可单独离线使用，内含实边行、单侧因子、选出的示例坐标和三个块的星表。浏览器直接计算问题的多项式，并用逐份试答显示剩下的候选。另由对照程序核验了 0 至 8 段、三种卡片的 27 张图、边色和 2,028 个输入读数。这个范围说明前端的抽测量，`check_tangent.py` 只负责上面的数学与模型复算。

[回研究目录](README.md)
