# 留空集合与选点的核验说明

[入门](pivot.md) · [证明](pivot-proof.md) · [实现](pivot.py) · [测试](check_pivot.py) · [导出 Lean](pivot_cert.py)

## 可以复算的四件事

在本目录运行以下命令。Python 3.10 或更高版本，标准库即可。最后一行要求先按项目说明在 `../Lean` 中运行 `lake build`。

```sh
python -B -X utf8 check_pivot.py
python -B -X utf8 check_pivot.py --full
python -B -X utf8 pivot_cert.py
python -B -X utf8 pivot_cert.py --lean
```

1. **形式行表**。用固定随机种子在一至六个变量上生成行表。包含线性式重复、空表和预算边界。2,452 个满足次数的点表中 2,053 个进入本规则，3,528 个留空集合中 2,605 个进入本规则。所有可判定项与直接截断乘法一致。其余归入“超出范围”，从不按零计。另设两个专门测试，一个检查宽列，一个检查早停。
2. **足球**。`checks/pivot.json` 中 `moves` 每行依次为移出盘、移入盘、整数取法数、结果类型和补救点表。原方案和边号见[原记录](checks/twig.json)。`--full` 用原始曲面公式清分母，重查 163 次移动和 38 份补救，每次共 7,200 份相容薄片赋值。普通模式只对其中的示例清分母，所有移动仍逐一与整数取法数比对。
3. **历史记录**。从[已有的 76 份证书集合](certificates.py)只取每份几何步骤导出的圆盘数与拉链表，调用 `propose`。它不接收旧点表、旧消元路线或薄片颜色。它优先取两行的列，其次是三行的列，比较删后行数减秩、合成行长度和圆盘编号。产生零行的选择跳过。余表一旦满行秩，就停止选空盘，交给 `control`。没有找到就保留 `unresolved`。挑空盘这条策略没有完备性证明。
4. **独立 Lean 输入**。把新点表、实际端口、边标签、拉链表、空盘次序分别写出为受限的自然数列表。65 份输入为 64 份再求解结果加一份足球。`--lean` 逐份由 Lean 核对，未使用 `native_decide`。摘要在 [pivot-witnesses.json](checks/pivot-witnesses.json)。其中 `rank` 是余表的行秩，`empty` 按消元次序排列，`dots` 按盘号排列。点表可能与历史记录相同。用 `--only football --lean` 可以只跑足球。

## 同一批旧题的交叉对照

|原来的点表在本判别里的情况|新策略有解|新策略未解决|
|---|---:|---:|
|可按动态行数复核|43|1|
|在中途遇到四行或更多|21|11|

同一批 76 份里，若一开始就要求所有空盘各至多涉及三行，只有 2 份满足。先取当前行数最少的空盘，能复核 44 份旧点表。重新选空盘得到 64 份，其中 62 份与原点表不同。最大的输入有 320 个顶点。旧题本身已经有成功解。这个结果测量的是从相同分解重求点表的能力，不能估计无偏新图的成功率，更不能用 12 份失败归纳出反例。原来的移动方向算法可以使用多列，后者的适用范围另外计算。

## 形式化范围

主工程添加 17 个 `FifteenPivot` 模块，107 条定理及辅助引理，使用 Lean 4 核对。

|读者关心的问题|声明入口|
|---|---|
|已有点，为何能加行？|[square_dark](../Lean/FifteenPivotSquare.lean) · [mix_rows](../Lean/FifteenPivotAdd.lean)|
|给定点表，能精确读出吗？|[binary_correct](../Lean/FifteenPivotLinear.lean) · [sweep_dynamic](../Lean/FifteenPivotZero.lean) · [checked_iff](../Lean/FifteenPivotRead.lean)|
|满行秩是必要还是充分？|[reduce_onto 与 expand_onto](../Lean/FifteenPivotImage.lean) · [required](../Lean/FifteenPivotNeed.lean) · [fill_correct](../Lean/FifteenPivotFill.lean) · [exact_rank](../Lean/FifteenPivotReduce.lean)|
|指定空盘能否自动找点？|[choose_iff](../Lean/FifteenPivotReduce.lean) · [control_out、control_no、control_yes 与 certified](../Lean/FifteenPivotControl.lean)|
|最大度三的简单圆盘图呢？|[on_graph 与 graph_setup](../Lean/FifteenPivotGraph.lean)|
|具体点表也核对了吗？|[test_iff 与 fixed_cert](../Lean/FifteenPivotControl.lean)|

`checked` 用初始三行上界。`control` 和 `testPlan` 使用按实际次序判别的动态条件。Lean 的真值条件逐条写明行内无重复、使用的变量范围和点数。整个球面几何到系数的对应仍采用[书面推导](foam.md)，Python 和页面的实现均未从 Lean 自动提取。
