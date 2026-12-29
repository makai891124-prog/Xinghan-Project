# 用接缝重建球面组

[例子](sector.md) · [证明](sector-proof.md) · [复核器](check_sector.py) · [原始输出](checks/sector.json)

```sh
python -B sector.py turn
python -B sector.py D
python -B sector.py C
python -B check_sector.py
```

只需要 Python 标准库。照片编号 $B$ 的第 $i$ 个低位是 `axes[i]` 上的读数。`q` 是薄因子个数，`rank` 是这些行的二元秩。`genus` 是总亏格。`components` 给出各个分量在同一套基上的二进制列，每条实际厚边恰好在其中一列取 1。`odd` 的低位依次对应这些列。`dimensions` 给每一层保留的实际可达列数。

## 复核的两条独立路径

选点端只用二进制消元。另一路保留每张圆盘的身份，按真实赤道边粘合。在每条三岔缝连接两张厚片，计算连通分量。再直接列出薄片的所有允许读数。逐组核对以下各项。

- 投影集合、各组内部记录数、每张连通曲面实际经过哪些边。
- 双色曲面半欧拉数，单块交换造成的变化，全部交换的联合作用。
- 在实边基上把规定长度的全部点表按重数取遍。将逐项分式通分后，检查整个多项式分子等于零或公共分母。把这一个比特与分组判据比较。另查较少点数、限制位置、矩阵法和长接头压缩。

|复核量|[上一节](residue-checks.md)的 184 对记录|另取 9 对拼接记录|
|---|---:|---:|
|投影组数|1,021|264|
|重建内部读数|3,054|864|
|全为球面的组数|892|84|
|逐分子核对度零点表|18,602|324|
|其中确为 1|2,934|9|
|独立核对低于几何点数|1,900|72|
|二点矩阵与分组试读对照|19,548|29,304|
|给出并复查一张成功点表|127|6|

184 对中 59 对是同一侧的镜像封口，另用单侧薄行独立条件，逐组核对实边划分和奇偶要求。里面有 47 对允许的所有位置都暗，另有 10 对几何次数已经排除。上表是固定输入的交叉检查，不能据此估计一般图的成功比例。

再在 13 段和 300 段三种端部上各取一种连接序列。逐组比较完整记账和先压缩接头的做法，得到相同的球面组和同一矩阵。若 $u\wedge v$ 记 $uv^T+vu^T$，三种矩阵按各自的轴序分别为 $0,\ 8\wedge128,\ 12\wedge128$。这里的整数均指二进制列。所有长例在[数据文件](checks/sector.json)末尾。

## Lean 的边界

主工程的 `FifteenSector` 共八个文件、46 条声明。

- [Pascal](../Lean/FifteenSectorPascal.lean) 和 [Signed](../Lean/FifteenSectorSigned.lean)按帕斯卡恒等式证明首项，允许负幂次变化、零变化和空表。
- [Origin](../Lean/FifteenSectorOrigin.lean) 和 [Budget](../Lean/FifteenSectorBudget.lean)从同一份清分母恒等式、欧拉及分量计数输入得到奇偶判据。主结论为 `origin_test`。
- [Remainder](../Lean/FifteenSectorRemainder.lean)证明消元中右端比特的正确性，矛盾行排除全部提升，厚行异或的已证表示给出奇偶读数。
- [Search](../Lean/FifteenSectorSearch.lean) 和 [Machine](../Lean/FifteenSectorMachine.lean)证明共享提问、归零和翻动状态时列张成判据的两个方向。
- [Pairs](../Lean/FifteenSectorPairs.lean)证明需求位数与次数的奇偶关系，分别处理同块、指定两块和超过两块的情形。

这些声明不以任何具体的平面构型清单为前提。几何分组的适用性、线性方程解数与分量对应、脚本中整数位打包及其具体执行仍由[纸面证明](sector-proof.md)和复核支撑。
