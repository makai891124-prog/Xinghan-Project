# 移动原点和共享虚线的核验记录

[从四格开始](mirror.md) · [五问与九问](questions.md) · [推导](mirror-proof.md) · [试验 27](mirror.html) · [试验 28](questions.html)

## 不限规模的证明

本次增加 28 个 `FifteenMirror` 模块、190 条定理和辅助引理。合并时工程总计 12,112 条。验证命令在 `four-color/Lean` 运行。

```text
python -B -X utf8 verify.py --replay
```

重放使用 `leanchecker --fresh`，另核对[声明索引](../checks/proofs.tsv)及[依赖表](../checks/axioms.tsv)。`window`、`solves_exactly`、`all_seventeen` 和 `joint` 报出的公理均为 `propext`、`Classical.choice`、`Quot.sound`。涉及有限域三个指数和小型观察器时，证明有逐项核对。没有在 Lean 里导入计算机生成的平面图可约构型分类。

|数学问题|可以从哪里看|
|---|---|
|漏一个位置、十七种作用、最短测试、五问与九问的代价|[观察规则及14 个相关模块](questions.md)|
|同一条边如何在两端共用|[Rim](../Lean/FifteenMirrorRim.lean) 的 `web` 与 `Layout`，[Move](../Lean/FifteenMirrorMove.lean) 的 `route`|
|能闭合的各条环如何装回同一张网|[Seats](../Lean/FifteenMirrorSeats.lean)、[Names](../Lean/FifteenMirrorNames.lean)、[Build](../Lean/FifteenMirrorBuild.lean) 的 `feasible` 与 `restore`|
|为什么固定代表以后无重计|[Pin](../Lean/FifteenMirrorPin.lean) 的 `pinning` 与 `exact_pins`，[Filter](../Lean/FifteenMirrorFilter.lean) 的 `pinned`|
|怎样取得每条环的因子与整个乘积|[Weight](../Lean/FifteenMirrorWeight.lean)、[Separate](../Lean/FifteenMirrorSeparate.lean) 的 `exact_factor`、[Lit](../Lean/FifteenMirrorLit.lean) 的 `per_ring`|
|为什么相同的虚线只变换一次|[Forward](../Lean/FifteenMirrorForward.lean) 的 `forward_formula`|
|任意匹配和只给偶环预放一点|[Repeat](../Lean/FifteenMirrorRepeat.lean) 的 `flat_repeat`、[Control](../Lean/FifteenMirrorControl.lean) 的 `window`、`preserve_all`|
|按图选点、输出与存在条件|[Search](../Lean/FifteenMirrorSearch.lean) 的 `solve`、`output_ok`、`solves_exactly`、`original`|

### 最短的上手例子

三棱柱的虚线用 6、7、8 编号。两层的入边分别是 0、1、2 和 3、4、5。每个括号的第一个数是环边，第二个数是虚线。下面的程序只输入这些编号。

```lean
import FifteenMirrorSearch
import FifteenMirrorMean
open Xinghan.Marked Xinghan.Marked.Mirror

def prism : List (List (Nat × Nat)) :=
  [[(0,6),(1,7),(2,8)],[(3,6),(4,7),(5,8)]]

#eval Mirror.web prism
#eval matching prism
#eval anchors prism
#eval (solve prism).map fun d =>
  ((List.range 9).map (fun x => dots (d x)), score (Mirror.web prism) d)
#eval (depth five, cost five kinds, depth preferred, cost preferred kinds)
```

实测 `matching` 为 `[6,7,8]`，`anchors` 为空，得到 `[0,0,0,0,0,0,0,1,2]`，原式直接求值得到 `Q.exp P.z`，即域元素 1。两棵树输出 `(5,78,5,72)`。不同程序若用不同编号或边序，第一份点表可能也不同。

## 实现的独立检查

在 `four-color/marked` 里用 Python 3.10 以上版本的标准库运行

```text
python -B -X utf8 mirror.py
python -B -X utf8 check_mirror.py --full
```

[构造程序](mirror.py)不读取合法着色。[测试程序](check_mirror.py)另行枚举小图着色，核对固定虚线的分量值，再用全部着色直接重算最终的每一格。这样即使两个相同的错误在最后相互抵消，仍能从中间表看出差异。

|检查|结果|
|---|---|
|长度 0 到 10 的字母串|88,573 条。三起点逐步走、片段合成与前缀缺口一致|
|所有三段的不同作用|$17^3=4913$ 种组合，核对两种括号顺序|
|辨认十七类的决策树|2 类用 3 问，9 类用 4 问，6 类用 5 问|
|两个五边形各自的 243 种虚线取值|各有 30 种通过。同序时共有 30 种，内圈隔位时共有 0 种|
|十个小例子，含空网、平行边、两个不平面例子、带桥例子|合计 56 组匹配，其中 12 组留下奇环。所有代表预设和所有虚线补法共 49,924 对，逐项一致|
|十二面体，固定十条辐条为虚线|剩一条十边环和两条五边环。60 组相容的虚线取值，59,049 份虚线点表中有 9,180 份读出 1。每格都用原式复算过|

[试验 27](mirror.html)直接在四格上累加，列出没去过的位置。对三角形、正方形、五边形、内圈隔位五边形，将网页的全部点表按字典序与 Python 的逐轴变换对照，结果一致。[试验 28](questions.html)对十七个谜底逐个运行两种规则，并测试退一问再重来。两页分别在 320、375、580、880、1160 像素宽度下检查了按钮与横向溢出。

这些例子说明了程序在所列输入上的表现。一般命题的依据是前面的符号证明，无桥平面网的共同存在性仍然没有在这里解决。
