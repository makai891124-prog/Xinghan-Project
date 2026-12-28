# 怎样复核三列还原和两处接合

[从初中数学读起](span.md) · [推导](span-proof.md) · [互动实验](span.html) · [数据](checks/span.json)

## 十分钟之内可以先看什么

在本目录运行。前两条只需标准库，建议 CPython 3.10 或更高版本。

```sh
python -B -X utf8 span.py 0101 --choose
python -B -X utf8 check_span.py
```

第一条从操作记录重新消元，两份边色均由读数产生。`read_back` 为读回的词。`--choose` 另做一次只查表的计算，把完全相同的行归为一组，再从代表中选出三列。第二条按胞腔和分母独立复核，包括主程序不需要的薄片赋值枚举。保持 [Lean 目录](../Lean/) 在相邻位置。直接打开 [span.html](span.html) 可离线操作，页面取六段，内嵌数据也受第二条命令核对。

若要重放所有主工程证明，使用项目锁定的 Lean 4.37.1。完整重放比看小例耗时长。

```sh
cd ../Lean
python -B -X utf8 verify.py --replay
```

## 三份证据分别做了什么

1. **构造**。[span-input.json](checks/span-input.json) 只存顶点排列及操作，不含颜色。`base` 按给定的顶点顺序逐步验证逆操作，核验共同的旋转序和实边编号。[span.py](span.py) 用 [moments.py](moments.py) 消元，按二元线性掩码求域函数乘积与迹，再逐段接入。以四列交点公式、三列着色公式和直接求值互相对照。
2. **原式复算**。[check_span.py](check_span.py) 用 [check_foam.py](check_foam.py) 重建盘、缝和四面体，按 [check_contact.py](check_contact.py) 接回实际薄片。逐实边合并左右盘，再枚举满足局部约束的赋值。[check_moments.py](check_moments.py) 对每种双色曲面数胞腔，在三个形式变量的二元多项式环中通分，检查整个分子等于零或整个分母。此路与构造共享输入、基础图和操作约定，未调用域函数权计算来决定真值。
3. **一般推导**。Lean 核对有限域代数、明列三岔口、通用量词和提问策略。图的旋转序、从操作提取掩码和胞腔对应、切球几何与原始泡沫多项式性质还依赖书面论证和实例校验。没有把整个低维拓扑形式化，也没有把实例验证升级为所有无桥图的存在性证明。

## 计算量和对照组

|内容|实际检查的范围|
|---|---|
|最初观察|核心自配对第 119 和第 40 号，两个 24 顶点实例。每个 12 份相容记录，亮 236 / 666 格，单处类型都一样，但 204 对读数不同。其间 36 对同面读数和 12 行的总数有变化。$(4,28)$ 分别为 1 和 0|
|长链|长度 0 至 3 的所有词，共 15 个。长度 4、5 各看全零和仅末位为一，共 19 个。前一对照的第 40 号与长度零重合。连第 119 号在内，共通分检查 48,480 对含重复的实际位置|
|控制比较|同长度共有 37 次不同词的两两比较。检查对角、零行、每行总数、每个同面格、差异矩形与改动位数。按三处实在的顶点检查每列至少一次全暗|
|无点替换|0 段和两种 1 段，各取 9 个核心列类的 45 种无序可重复代表对，分别接四或六顶点部件。另测 1 至 3 段中最后一位的两种状态和三种部件。共 $3\cdot45\cdot2+3\cdot2\cdot3=288$ 次，逐次重新计算扩大后的原始无点求值|
|长例|长度 2,026，选择 $w_i$ 为 $i$ 的二进制中 1 的个数的奇偶。16,232 个三岔口、24,348 条边。核验两份逐边解码、读回每位和公共点位。此例没有构造完整的二次大小矩阵，也没有穷举赋值|

第 40 和 119 号是在寻找相同单处类型时发现的。中间段是按出口一致、内部不同来挑的。原探索按 `51871 + j` 作顶点顺序种子，`2135 + j` 作 [trail](policy.py) 种子，$j$ 被三整除时用 `geometry`，其他用 `random`。这些数只解释例子的来历。冻结文件才是复算输入。例子经过挑选，不用于估计随机图上的频率。

## 18 个 Lean 文件怎样读

统一前缀为 `Xinghan.Marked.Contact.Span`。每行列出可以先打开的文件和可搜索的结论。

|依次打开|核对什么|
|---|---|
|[Local](../Lean/FifteenSpanLocal.lean)|`local_view`、`same_partner` 在已说明的 `Root` 和 `Law` 假设下把单处接合读数还原到对角与非零行|
|[Trace](../Lean/FifteenSpanTrace.lean) · [Link](../Lean/FifteenSpanLink.lean)|`two_terms`、`reduction`、`matching`、`any_length` 核心两项与中间段的透明传递|
|[Matrix](../Lean/FifteenSpanMatrix.lean) · [Counts](../Lean/FifteenSpanCounts.lean)|`meaning`、`certificate`、`retrieve`、`row_counts`、`cross` 核对非零、读回和差异矩形|
|[Layers](../Lean/FifteenSpanLayers.lean) · [Boundary](../Lean/FifteenSpanBoundary.lean)|`short_path`、`all_short_iff`、`same_face`、`invisible_change` 处理所有长度。路径允许每块内部补全，面经过首切口时服从 `Outer` 的几何事实见推导|
|[Flow](../Lean/FifteenSpanFlow.lean) · [Colors](../Lean/FifteenSpanColors.lean) · [Adaptive](../Lean/FifteenSpanAdaptive.lean)|`read3` 适用于任意满足奇偶和不全同条件的二值表。`recover_three`、`zero_two`、`two_steps` 处理本族的实际列|
|[Graph](../Lean/FifteenSpanGraph.lean) · [Cover](../Lean/FifteenSpanCover.lean) · [Rank](../Lean/FifteenSpanRank.lean)|`net`、`all_parity`、`three_sufficient`、`three_necessary`、`unlabelled_recovery`、`six_lines`、`cover_iff`、`all_rows`、`independent` 落实全体三岔口及列判据|
|[Question](../Lean/FifteenSpanQuestion.lean) · [Price](../Lean/FifteenSpanPrice.lean) · [Learn](../Lean/FifteenSpanLearn.lean) · [Fixed](../Lean/FifteenSpanFixed.lean)|`test`、`pressure`、`exact_time`、`fixed_time` 处理任意未知位置集合和全程错报额度|
|[Patch](../Lean/FifteenSpanPatch.lean)|`replace_all`、`costs` 在三臂条件下证明重复代点的逐项权和度数恒等式。实际球面部件的存在和接法另行核对|

这 18 个文件新增 143 条定理和辅助引理。已有的 [FifteenSpan.lean](../Lean/FifteenSpan.lean) 属于此前的工作。计数来自[声明索引](../checks/proofs.tsv)，依赖见[公理表](../checks/axioms.tsv)。固定小域、标签数组和局部输入使用 Lean 的 `decide`。任意段数、任意错报数的结论靠等式和归纳得到。没有对所有平面三价网作计算机辅助构型分类。

[回到实验](span.html) · [全部工作](README.md)
