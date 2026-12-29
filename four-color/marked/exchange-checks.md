# 同图同位置的逐项复核

[初读](exchange.md) · [证明](exchange-proof.md) · [动手](exchange.html) · [原始数据](checks/exchange.json)

## 哪两套记录？

边号和盘号从零开始。[程序](check_exchange.py)固定顶点处的循环次序。十个面中有六个四边形和四个六边形。图的 24 条边无环、无重边、无桥。遍历删除零、一、两个顶点的 137 种操作，余图始终连通。遍历中也检验二分性。实验页采用相同的端点对，按统一的循环方向画出。

- 甲依次抽掉横档 23、20、12、0、2、15、1、3。
- 乙依次抽掉横档 23、20、0、4、5、1、2、3。

两条记录都是从 16 个顶点拆到空集。用 [foam.reductions](foam.py) 在当前图上找唯一指定的拉链动作。每次核对循环次序，倒放得到七张起始盘、八个因子，度零需六个点。边 13、14、16、17 直接命名为 0、1、2、3，对应 A、B、C、D。其余盘按各自的生成顺序改名为 4、5、6，对应 X、Y、Z。两边的 X、Y、Z 无须是相同的内部对象。它们都留空。

将两份结果的原图、边界 24 个标签、八行因子、全部指定盘名逐一对照 [Lean 的具体输入](../Lean/FifteenExchangeWeb.lean)。只比较最后一串 0、1 不能发现边名错位。此例是为区分两种预测条件主动寻找的例子，不能用来估计这种差异有多常见，也没有证明顶点数最小。

## 三笔账

1. [exchange.response](exchange.py) 只看八个因子和留空盘。按位置给 X、Y、Z 各分配两行。甲还剩 9 个出现奇数次的行号对，乙有 6 个。把它们作用到 A、B、C、D 以后，依 CD、AC、AD、BC、BD、AB 的顺序，得到 111110 和 111111。以 CD 为先的最短分解为 `(11,7)` 与 `(11,7) + (2,1)`。整数为位掩码，最低位表示 A，故 11 代表 A、B、D。
2. 在每个括号里直接任选一项，保留所有重复取法，整数计数分别为 `1 1 3 1 3 4` 与 `1 1 1 1 1 1`。再用 [foam.verify](foam.py) 检查每份报 1 的标记。
3. 完成前两步后，将两份拆法分别同自身的镜像接合。用 [check_moments.raw 和 cleared](check_moments.py) 独立地从薄片着色和双色曲面的欧拉数计算原始分式。甲有 102 份相容记录，乙有 108 份。十二个点表逐一通分，分子为零或等于公分母，全部符合前两种读数。这里枚举薄片颜色仅用于独立复算，见[公式和几何假设](foam.md)。

## 核验范围

[Lean 4.37.1 主工程](../Lean/Study.lean)本次增加 15 个模块、70 条定理及辅助引理。具体网由端口表给出，Lean 核验端口、系数与三边标号的逻辑关系。平面嵌入、拉链动作生成、双色曲面解释和 Python 动态规划仍由程序或纸笔论证负责。

|核验内容|证明入口|
|---|---|
|标记次数、两行、一次换位、读数的次序|[mark_total](../Lean/FifteenExchangePair.lean) · [two_of_exact](../Lean/FifteenExchangeRead.lean) · [forecast、boundary_iff、excluded](../Lean/FifteenExchangeLaw.lean)|
|两份可消元历史何时一致|[compare_contracted](../Lean/FifteenExchangeScan.lean)|
|端口、前两步、六个实际读数|[frame、left_exact](../Lean/FifteenExchangeWeb.lean) · [remaining](../Lean/FifteenExchangeResidual.lean) · [observations](../Lean/FifteenExchangeCode.lean)|
|排除所有次序、两份成功、五格预测不可能|[no_order](../Lean/FifteenExchangeLimit.lean) · [shared、indistinguishable](../Lean/FifteenExchangeSignal.lean)|
|每步消零和任意竞争表示的缩减|[left_off、right_off](../Lean/FifteenExchangeLayer.lean) · [trim_collapse](../Lean/FifteenExchangeShear.lean) · [deflate](../Lean/FifteenExchangeDeflate.lean)|
|算法、上界、最短性、实例项数|[build_ok](../Lean/FifteenExchangeProbe.lean) · [shortest、marking_shortest](../Lean/FifteenExchangeMinimum.lean) · [at_left、at_right](../Lean/FifteenExchangeCost.lean)|

在本目录执行以下命令。第一行只用 Python 3.10+ 标准库，最后一行重放整个 Lean 工程，耗时较长。

```sh
python -B -X utf8 check_exchange.py --full
cd ../Lean
python -B -X utf8 verify.py --replay
```

全量程序测试固定随机种子 160024。空盘 0 至 4 张，总盘数从空盘数加二到 8，每对大小 100 组，共 2,500 组二元线性表。对照 [truncated](foam.py) 的逐项乘积，检查 20,500 个位置及每份返回的点表、空盘顺序和行序互换、最短分解与秩。87 组需要多于一项，最大三项。`wide.peel` 对 430 组返回暂未处理，其中 334 组确有非零位置。统计针对这个输入生成器，既不估计平面网的分布，也不声称所有未处理输入都需要多项。
