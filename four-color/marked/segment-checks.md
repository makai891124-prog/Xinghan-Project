# 三种重放，分别在检查什么

[手算](segment.md) · [证明](segment-proof.md) · [互动](segment.html) · [原始记录](checks/segment.json)

## 1　从纸笔到实边

在本目录，用 Python 3.10 或更高版本运行。只用标准库与仓库里的模块。

```sh
python -B -X utf8 segment.py
python -B -X utf8 check_segment.py
```

也可以只取五列这一个例子。

```python
from segment import A,C,both,order,quota,bill,addresses
from wheel import read

s=((3,0),C,A,A,A)
assert quota(bill(s)) is None and order(s) is None
u,v=both(bill(s))
for w in (s,u,v):
    dots=addresses(w)
    print(w,dots,read(len(w),dots))
```

三行的实边编号分别是 `(2,3,3,5,6)`、`(2,3,0,5,6)`、`(2,3,8,9,7)`。读数是 0、0、1。`addresses` 固定选一种上下圈分配。要把原有的上、下、横档三元组整体移动，用 `reorder_physical`。

## 2　Lean 4.37.1

在相邻的 [Lean 目录](../Lean/) 运行 `python -B -X utf8 verify.py --replay`。程序构建全工程，核对声明和公理依赖，再用 `leanchecker --fresh` 重放。在 [proofs.tsv](../checks/proofs.tsv) 按文件前缀 `FifteenCut` 可取到 19 个模块的 123 条定理和辅助引理。命名空间为 `Xinghan.Marked.Cut`。

|问题|入口|
|---|---|
|部分平移、16 个作用与合成|[Domain](../Lean/FifteenCutDomain.lean)、[Pack](../Lean/FifteenCutPack.lean)、[Glyph](../Lean/FifteenCutGlyph.lean) 中的 `displacement`、`faithful`、`packed_join`、`after_assoc`|
|两列提问和所需的位数|[Question](../Lean/FifteenCutQuestion.lean)、[Padding](../Lean/FifteenCutPadding.lean)、[Budget](../Lean/FifteenCutBudget.lean) 中的 `key_complete`、`fixed_width`、`domain_exact`、`three_bits`|
|九格表的下界与充分性|[Linear](../Lean/FifteenCutLinear.lean)、[Contract](../Lean/FifteenCutContract.lean) 中的 `nine_bits`、`summary`、`same_table`|
|同一原始入口，逐处允许，三处共同阻挡|[Chart](../Lean/FifteenCutChart.lean)、[Witness](../Lean/FifteenCutWitness.lean) 中的 `valid_iff`、`gauge`、`no_domain`、`triangular`、`true_length`|
|每列有多少点|[Range](../Lean/FifteenCutRange.lean)、[Assign](../Lean/FifteenCutAssign.lean)、[Quota](../Lean/FifteenCutQuota.lean) 中的 `width`、`forced`、`slender`、`quota_iff`|
|只能整列移动|[Stock](../Lean/FifteenCutStock.lean)、[Build](../Lean/FifteenCutBuild.lean)、[Mix](../Lean/FifteenCutMix.lean)、[Permute](../Lean/FifteenCutPermute.lean) 中的 `stocked`、`at_zero`、`at_one`、`light`、`inventory`|
|回到实边的求值和两种操作的结合|[Mount](../Lean/FifteenCutMount.lean)、[Both](../Lean/FifteenCutBoth.lean) 中的 `real_quota`、`real_swap`、`real_both` 和五列例 `mixed`|

这些结果沿用 [Wheel.complete](../Lean/FifteenWheelPhysical.lean) 的实边模型，前提是列名互异、首尾约定匹配、封口已指定。`real_swap` 的排列对象是圈点总数与横档点数。把上、下两个实边分别原样搬回去的队列算法、每点可取不同实边的加强、向量迹计数、菜单计数和从影片到嵌入泡沫的几何解释保留在书面或程序层。没有用有限长度检查推得任意长度。

## 3　独立程序怎样查错

[check_segment.py](check_segment.py) 做以下检查。

- 不调用部分平移公式，逐个用二项式系数重算长度 0 到 4 的 7,381 个开片段。另查 16 个代表、256 个乘积、4,096 个结合次序、120 对不同作用，以及 512 张形式表各九次提问。
- 三到六列共 114,105 份无序实边点表。两圈对应边在所有独立的曲面记录上标签相等，核对这一点后把相同的列数据合并，留下 14,764 份需要直接通分的读数。用 [check_moments.py](check_moments.py) 的独立曲面公式得到原始求值，对照 [wheel.py](wheel.py) 的指数路径、[segment.py](segment.py) 的部分平移和每类成功放法的总数。没有把相同的上下分配重复当成独立的曲面计算。
- 把这些结果按定序的列点数分成 633 组，390 组可行。按无序的整列库存分成 266 组，143 组可行。把输出逐一放回原始结果表。对双控制另按列点数的多重集合检查。
- 三到十列，合计 63,283 个总数正确、各列至多三点的向量，22,425 个只靠列内调整即可成功。全部向量都用双控制给出方案，并检查每条实边至多一点。三到十五列，7,144 种平衡且每列可用的库存中恰有 26 种全 B 或全 D，余下 7,118 种都能重排。每种再取一份固定种子生成的上下圈分配，逐列核对三元组和实边读数。
- 128 组额外的局部菜单，直接展开所有选择，与 16 格累加器比较。网页另有手动挪点、换列和换起点的入口，可离线使用。网页中的蓝点是圈点，棕点是横档点，深色模式对应浅色字。

这里的有限检查用来发现实现错误。研究目标要求所有无桥平面三价网，以上结论只覆盖所述固定封口的棱柱族。
