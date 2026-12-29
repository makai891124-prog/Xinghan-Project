# 从原图复读，核对两种记忆

[小实验](listen.html) · [入门](listen.md) · [推导](listen-proof.md)

## 复算

在本目录用 Python 3.10 或更新的版本执行。数学程序只用标准库和本目录模块。含 Lean 的一行需要先在 [Lean](../Lean) 目录 `lake build`。

```text
python -B listen.py
python -B check_listen.py
python -B check_listen.py --full --lean
```

- [listen.py](listen.py) 按四个指数和一个总余数保存，用五条边写回。`recover` 只接受相容的二十四位记录，识别时会再合成一次，检查不同副本给出的总量是否矛盾。`witness` 返回能分开两份记忆的第一题。
- [check_listen.py](check_listen.py) 从完整的八角图重新按共享边号生成 24 个合法实现。把各边对三个指数的贡献按位分组，逐份求和，定距离抽出若干整行再用朴素求和比较。核对 $19,683\times27=531,441$ 个闭合读数。直接读出的亮灭和五位记忆的预测一致。用这 24 个完整实现验证具体立方体，和判定一般三价网有没有合法实现是两回事。
- 在 19,683 张旧表中，5,103 张对三根接线始终全灭，其余九种外部响应各 1,620 张。若另记旧表费用，共 68 种记录。允许内部继续加点时，243 类各有 81 份旧表。每个编号都能写回。第 130、232 号的第一问差异在第十二格，各给 3 号边、1 号边加一点。
- 另从所有可能的题目提取二元测量行。每组有 81 条不同的行。按费用从低到高做二元消元，三组八次增秩的费用依次为 $(0,3,3,3,3,3,3,3)$、$(2,2,2,2,2,2,2,2)$、$(1,1,1,1,1,4,4,4)$。这个有限检查独立于 Lean 的下界证明。
- `--lean` 核对 243 份编号、九条边上的写入值和 5,832 个由 Lean 简化公式给出的二值预测。`reading`、`recorded` 和 `summary_eq` 在内核中把公式接到原始求和。浏览器独立从边表生成所有实现，逐份核过 19,683 张旧表和 243 份规范写法，含五种视口、明暗主题、选择不同提问和修改两张点表。

## 证明路径

|问题|入口|
|---|---|
|不预设相容记录存在，任意共同的后续加点|[same_iff](../Lean/FifteenListenFuture.lean)|
|三线能听见什么|[real3](../Lean/FifteenListenSeal.lean) · [sealed_iff](../Lean/FifteenListenSix.lean)|
|外部十态的最少提问和最低点数|[threshold](../Lean/FifteenListenDecision.lean)|
|同一个立方体的内部实现怎样得到|[concrete](../Lean/FifteenListenCube.lean) · [only_four](../Lean/FifteenListenFour.lean) · [summed](../Lean/FifteenListenChord.lean)|
|允许继续修改，何时可以合并|[moves](../Lean/FifteenListenStore.lean) · [isolate1](../Lean/FifteenListenMove.lean) · [recovered](../Lean/FifteenListenRecover.lean) · [short_iff、replay](../Lean/FifteenListenSame.lean)|
|五条边反写，精确的 10 类和 243 类|[saved](../Lean/FifteenListenWrite.lean) · [full](../Lean/FifteenListenCount.lean) · [only_outside、open_inside](../Lean/FifteenListenMemory.lean)|
|为什么线性差空间决定固定问数|[beam](../Lean/FifteenListenLinear.lean) · [extended](../Lean/FifteenListenExtend.lean) · [eight](../Lean/FifteenListenEight.lean) · [optimum](../Lean/FifteenListenOptimal.lean)|
|为什么多问也无法省点|[charge_fee](../Lean/FifteenListenFee.lean) · [alternate](../Lean/FifteenListenRow.lean) · [from_five](../Lean/FifteenListenWire.lean) · [heavy](../Lean/FifteenListenHeavy.lean) · [double_minimum](../Lean/FifteenListenTotal.lean)|

24 个模块在 `Xinghan.Marked.Listen` 命名空间。一般公式、具体图和费用下界分开核验。固定题目的下界不假定事先只能动 3、4、8 号边，允许任意九条内边共同变化。
