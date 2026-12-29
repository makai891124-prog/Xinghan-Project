# 纬线、观测架与圆点的复算记录

[手算](latitude.md) · [证明](latitude-proof.md) · [选点](needle.md) · [实验 22](latitude.html) · [实验 23](needle.html)

## 数学证明

新增 40 个 Lean 模块。`Meeting` 14 个、79 条定理和辅助引理，`Latitude` 19 个、104 条，`Needle` 7 个、29 条。另把原来 [`pin_signal`](../Lean/FifteenWindow.lean) 内的一段抽出作为 `pin_read`，合计增加 213 条。主入口是 [`Study`](../Lean/Study.lean) 和 [`from_dimensions`](../Lean/FifteenNeedleRings.lean)。本次合并时工程 11,641 条声明，图族参数不设上限。使用布尔值、小有限域运算表、自然数与整数推理，未引入一份平面图构型分类表。

在 `four-color/Lean` 下可运行

```text
python -B -X utf8 verify.py --replay
```

这会核对索引及公理依赖，并由 `leanchecker --fresh` 重放。`from_dimensions` 与 `ring_signal` 报出的公理为 `propext`、`Classical.choice` 和 `Quot.sound`。其中使用经典选择的数学证明与具体数据上的可执行函数可以分开检查。

最小试算在项目 Lean 环境内执行以下代码。这里第二个参数 0 表示一层，边序为三价点面表中最后一次出现的顺序。

```lean
import FifteenNeedleRings
open Xinghan.Marked Xinghan.Marked.Needle

def trial3 := automatic (n:=3) (by decide) 0
#eval ((names (rings 3 0)).map (fun e => dots (trial3 e)))
#print axioms from_dimensions
#print axioms ring_signal
```

输出 `[0, 0, 0, 1, 0, 0, 2, 0, 0]`。与 Python 输出按同一边序排列后的结果一致。没有让 Lean 枚举大图的全部点表。

## 可独立复算的有限实验

在 `four-color/marked` 目录下用 Python 3.10 或更新版本。以下操作只使用标准库。`--full` 将重算多张完整表，消耗比小例大。

```text
python -B check_latitude.py
python -B check_latitude.py --full
python -B needle.py 5 2 --full
python -B needle.py 5 2 --path 0 --full
python -B needle.py 5 1001
python -B needle.py 9 89
```

默认第零列出发、每一步都往左斜走。`--path` 接收 $L-1$ 个字符，0 表示直走，1 表示斜走。`needle.py` 的 `--full` 打印边对、标记和逐次三项读数。`check_latitude.py` 的 `--full` 扩大测试范围。

### 先把所有小图的类别位翻一遍

[`check_signs`](check_latitude.py) 从头枚举 $p$，对每一份独立回溯可用的 $q$。核对居中分组、整类翻转与可观察位置的全集，另在每份 $p$ 上尝试翻每个顶点一次。

|圈长 × 层数|最少改动的 $(p,q)$ 数|可行分组中偏移类数的范围|去点后仍有奇圈|新邻点相斥|修复成功|
|---|---:|---|---:|---:|---:|
|3 × 1|12|1|76|54|30|
|5 × 1|20|1、2|616|140|140|
|3 × 2|24|1、2|1,712|192|144|
|5 × 2|40|1|47,472|960|720|
|3 × 3|48|1、2、3|21,220|714|594|

最右三栏的分母是 $(nL+2)2^{nL+2}$，包含改动前本来就不可行的表。范围栏统计所有可行表。限制到最少改动的表，偏移类数恒为 1。

### 再核对每次选点的分支

对下表四张图，遍历全部最少路线，将 [双向收缩](needle.py) 的逐步三个读数与独立 [Tait 赋值枚举](check_probe.py) 逐一比，共 510 次。最终读数还与匹配补圈、反方向收缩及[平移代数](probe.py)一致。下表只取第零列出发且全斜走时的完整点表。

|圈长 × 层数|三价点|带标签 Tait 赋值|固定第一点后的候选|其中读数 1|
|---|---:|---:|---:|---:|
|3 × 1|6|6|27|9|
|5 × 1|10|30|243|33|
|3 × 2|12|24|729|117|
|5 × 2|20|60|59,049|9,369|

在 [十二面体互动页](needle.html) 上切换直走和斜走，或拿掉第一点。两种路线都有相同的出口数，逐地址内容不同。浏览器用开放边字典先保留十个指数，再按每轴三项变换。Python 用线性空间和方向平移。以最后出现的顺序记十个居中边，点数地址为 $\sum_{j=0}^9 d_j3^j$。按地址递增，每个 0 或 1 写一个字节。四组表各有 59,049 字节。浏览器和 Python 的全表摘要在五种视窗尺寸下逐组一致。

|路线|第一点|读数 1 的个数|SHA-256 开头|
|---|---|---:|---|
|斜走|有|9,369|`1e0bbb992c278ce6`|
|斜走|无|8,802|`6361d9d79c406e4f`|
|直走|有|9,369|`bda58b6890d30248`|
|直走|无|8,802|`c1c36f12a161e4f0`|

完整摘要保存在 [`DIGEST`](check_latitude.py)。可在本地打开互动页，在浏览器控制台计算当时那张表的摘要。

```js
Array.from(new Uint8Array(await crypto.subtle.digest("SHA-256", totals[10])))
  .map(x => x.toString(16).padStart(2,"0")).join("")
```

### 加长和加宽分别会怎样？

|圈长 × 层数|三价点|可选边|最宽截面|前向保留行数峰值|反向保留行数峰值|点数|有点的边|复算读数|
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|5 × 21|210|105|7|306|4|24|17|1|
|5 × 1,001|10,010|5,005|7|318|4|771|512|1|
|9 × 89|1,602|801|11|22,278|4|66|46|1|

前向一栏统计每步**作出选择以后**的非零行，未计暂存的三个候选。反向是每份后缀表的非零行峰值，所有后缀表要另外占空间。大图最终按反向面序重新收缩。这不是两份完全独立的程序。大图用同一套 `step`，小图才另外和枚举及平移代数比较。这里也不从三次测量推断精确增长率。
