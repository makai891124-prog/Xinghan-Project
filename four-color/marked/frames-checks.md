# 八种表怎样核对

[先看例子](frames.md) · [证明](frames-proof.md) · [直接动手](frames.html)

## 试一次

在此目录运行，Python 3.10 或更新版，标准库即可。

```sh
python -B -X utf8 frames.py 001101 --frame 6 --errors 2 --flip 4 33
python -B -X utf8 check_frames.py
```

第一行先做无错报的九问，再把预排的 71 个原始回答里第 4 和 33 个说反。返回方向 6 和原词 `001101`。程序只把规定的问句和答复交给解码器，方向和词留给最后判分。

对收到的新编号，调用 [frames.py](frames.py) 的 `recover(net,bit,goal,errors,flex)`。`net` 是带一致循环序的实际三岔口列表，每条边使用同一个非负整数名字。回调 `bit(a,b)` 每次只给一个整数 0 或 1。`goal` 取 `mark` 时只给共同点对，`color` 给按实际边名索引的配色，`table` 返回可查询的整张表。另返回问答记录。无错报随回答调整用 `flex=True`，带全程错报上限的预排用 `flex=False`。程序接受原来的一整张图也接受全局镜像。只对文中给定的操作族作保证。它不能仅凭几何形状确认提供读数的人确实用了约定的半泡沫。

## 几何、答卷和外部名字

[check_frames.py](check_frames.py) 从[统一输入](checks/span-input.json)重建实际的两面操作。每次核对方向、旋转序、实边、单元拼接及共同赋值。在 0 至 3 段的 120 份记录上重排顶点、边名和朝向，重新解码同一份物理表及一份允许的颜色。检查不向求共同点对的分支传入任何读数。

- 0 至 2 段使用闭泡沫原始多项式直接清分母，逐格核对 82,704 个无序位置。3 段的每份记录按全部相容赋值上的共同列分类。先核对归在同类的整行，再重算每类代表对，合计 2,880 处。
- 核心按每个三岔口的实际邻接求全部对齐，检查 16 个映射、八张表、八套归一配色、同面可辨性和共同位置。[表格记录](checks/frames.json)中的 `common` 是无序共同点对，`matched` 中 0 到 7 依次对应图中的 A 到 H。图中三色分别用实线、长虚线、短虚线表示。
- 问卷测试从 1 至 4 段、0 至 3 次错报的每个方向和词开始，逐对检查真答卷的最小距离。小例逐一试错位，其余使用可重放的样本。另有 7、23、64、257 段的 8 个方向，预算 0、1、2、5，共 6,704 局预排解码。`stress` 的列依次为段数、无错自适应问数、上述四个预算的预排问数。它们的作用是检查实现。
- [网页](frames.html)嵌入八张核心读数表和配色数据，标准复算会比对内容。网页只演示无错两种问法。它的六段开关没有隐藏调用外部服务。

## Lean 4

主工程新增 17 个文件、113 条定理和辅助引理。在 `four-color/Lean` 下运行 `python -B -X utf8 verify.py --replay`。命名空间为 `Xinghan.Marked.Contact.Span.Echo.Compass`。

|可以从哪里开始读|实际核对的内容|
|---|---|
|[Move](../Lean/FifteenFrameMove.lean) · [Reversal](../Lean/FifteenFrameReversal.lean)|三问识别八种方向、始终有效的 2 和 22、一段反射、半周不变性|
|[Mask](../Lean/FifteenFrameMask.lean) · [Shadow](../Lean/FifteenFrameShadow.lean) · [Witness](../Lean/FifteenFrameWitness.lean)|穷尽全部实边问题所需的三种投影及距离保持范围|
|[Bin](../Lean/FifteenFrameBin.lean) · [Meeting](../Lean/FifteenFrameMeeting.lean)|每段的三方向计数、两个局部答卷的交点以及同时选择|
|[Capacity](../Lean/FifteenFrameCapacity.lean) · [Floor](../Lean/FifteenFrameFloor.lean) · [Clean](../Lean/FifteenFrameClean.lean)|二值树容量、方向问题的最低成本、无错自适应和预排上下界|
|[Loop](../Lean/FifteenFrameLoop.lean) · [Strip](../Lean/FifteenFrameStrip.lean) · [Blocks](../Lean/FifteenFrameBlocks.lean)|沿圈望远镜消去、两张小表的局部距离、任意错报上限的问卷构造|
|[Decoding](../Lean/FifteenFrameDecoding.lean)|距离与唯一解码的双向关系，`fixed_exact` 给出任意预排成本|
|[Tint](../Lean/FifteenFrameTint.lean) · [Hue](../Lean/FifteenFrameHue.lean) · [Pressure](../Lean/FifteenFramePressure.lean)|整网三岔口同时成立、两表共享颜色、允许全局换名的配色目标。`fixed_color` 和 `color_need`、`color_achieved` 分别给出预排和无错自适应的精确代价|

形式论证以给定中心和两个小段的实边代数为起点。`Fits` 的可接受配色是两种显式列读法之一的整体改名，`Outputs` 还要求静态三岔口合法。它们为何恰好穷尽两面相容记录，需结合[前篇圆盘与接口的论证](echo-proof.md)。球面同胚与多项式表示的联系、面长路标的拓扑论证、Python 的程序正确性，以及 36 对共同位置的完整计数仍属书面论证或单独核验。有限范围内用到内核的 `decide`。没有把这些表当作一般平面网的不可避免构型集。

[返回目录](README.md)
