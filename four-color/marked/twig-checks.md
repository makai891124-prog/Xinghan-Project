# 复算圆盘标记

[入门](twig.md) · [证明](twig-proof.md) · [输入与记录](checks/twig.json) · [构造](twig.py) · [独立对照](check_twig.py)

在本目录用 Python 3.10 或更新版本运行，均只用标准库，离线可做。

```sh
python -B -X utf8 check_twig.py
```

重做一张足球并显示实际点位。

```python
from spheres import belts
from twig import cut_corners
plan, net, cert, edges = cut_corners(belts(5, 2))
print(plan.blocks, plan.dots)
print(sorted(edges))
```

`plan.dots` 按原来的三角形编号，`cert.dots` 按拆装过程中的起盘顺序。二者由实际边上的单变量标签对应。`edges` 选出放点处的实边，名字可以重复。所有记录中的编号从零起。`check_twig.py --write` 会改写记录，复算时不需要这个选项。

## 分开看三层检验

1. `place(rows)` 只看邻接表。优先删低度点，没有低度点时延长一条路径，选一棵树和一个收口。`verify_plan` 从头核对每一次删点的接触数、点数、余图和总次数。可在未指定平面轮序时使用。辅助图的最大度限制在此处检查。
2. `build(rows)` 再要求指定球面轮序、连通且至少有一条边。`cut_corners(ts)` 从有向三角形表开始。每次逆拆都检查剩余顶点连通、无自环、边配对和球面欧拉数。倒放时把每根横档及角边的真实标签与预定圆盘表对照。`checks/twig.json` 留下足球的整套端口、操作、选点和地址。加细两遍的两张图分别有 240 和 960 个顶点，结构证书给出 40 和 160 个点，这两张大图没有展开全部薄片赋值。
3. `check_twig.py` 在选好点后才用另一条路径核验。先逐条计数括号的端点选择。另用 [check_moments.py](check_moments.py) 按原始胞腔重建两半，通过实边把对应的片合在一起，列出相容赋值，再在三个独立形式变量上清分母。足球的整数选择数为 3，相容赋值数为 7,200，清分母得 1。12 顶点的例子先用四团，实测零份相容赋值，改用记录里的五次三角和一次拉链，实测六份，点放在 3、5、5 得 1。

测试还包括空图、孤点、树、三角、两个分量、共用接点和 80 份按固定种子扰动及改名的输入。它们可以重复或同构，不作为分类表。80 份都核对整数选择数和几何操作，其中至多 10 张圆盘的小例另算全展开式和原始分式。八面体的零目标系数用截断多项式另外核对。分支统计混合不同输入，并非一种概率分布。

## Lean 入口

进入 `../Lean`，按项目固定的工具链运行。

```sh
python -B -X utf8 verify.py --replay
```

|层次|文件与声明|
|---|---|
|有限图与局部生长|[Graph](../Lean/FifteenTwigGraph.lean) · [Path](../Lean/FifteenTwigPath.lean) 的 `path_stop` · [Fork](../Lean/FifteenTwigFork.lean) 的 `tree_exists`|
|前缘读数|[Front](../Lean/FifteenTwigFront.lean) 的 `split_front` · [Step](../Lean/FifteenTwigStep.lean) 的 `grow_tree` 与 `shut_tree`|
|补点与归纳|[Tree](../Lean/FifteenTwigTree.lean) 的 `place_live` · [Solve](../Lean/FifteenTwigSolve.lean) 的 `build`|
|顺序无关|[Order](../Lean/FifteenTwigOrder.lean) 的 `read_perm` · [Product](../Lean/FifteenTwigProduct.lean) 的 `transport`|
|充分性、必要性|[Exact](../Lean/FifteenTwigExact.lean) 的 `possible`、`criterion` 与 `marked_certificate`|
|实边端口|[Dart](../Lean/FifteenTwigDart.lean) 的 `same_rung`、`fits_darts`、`expanded_live`|

共 11 个模块，82 条定理及辅助引理。`Twig` 的存在性证明按任意有限列表归纳。Lean 没有调用 Python 分类，亦没有用足球的点位作为一般定理的假设。Python 代码未从 Lean 提取。球面、圆盘、奇异缝和原始求值之间另有[推导](foam.md)。
