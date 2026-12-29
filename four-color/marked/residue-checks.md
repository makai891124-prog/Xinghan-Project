# 两种求和与一个独立分母核验

[例子](residue.md) · [证明](residue-proof.md) · [生成器](residue.py) · [复核器](check_residue.py) · [归档](checks/residue.json)

在本目录，用 Python 3.10 或更新版本。无需联网、账号和量子硬件。

```sh
python -B residue.py --left same --dots 39
python -B residue.py --left turn --dots 39
python -B residue.py --left turn --dots 39 0 0 1
python -B check_residue.py
```

`coefficient` 和 `sdp` 以三元组列出 $s,d,p$ 指数，缺失项的系数为零。`probe` 报告实际提问，`construction` 给出特殊化的最少点数和一份点表。`status=one` 表示这份点表在原点成功。`too_few` 时程序仍给出点表，供复核更高次数的信息。另有零式导致的失败和全函数为零两类。超过项数上限时抛出 `Frontier`，无结论。

## 三种计算交叉

- 10 张小网各按固定种子取至多 6 条影片，连同自配对共 177 对。再加入一个各因子非零式但乘积为零函数的实例、30 顶点的两种接法和远端实验的四个端部，共 **184 对**。有 127 对能在原点成功，55 对有零因子，1 对无零因子却没有相容项，1 对有相容项但原点失败。对于后两类，直接核对了真实薄片，未把原因混用。
- 逐对换基、逆转消元顺序、另从薄片贴合算欧拉数和分母。枚举仅在独立复核端使用。其 3,054 个相容项按图分别求和。把输出按 $s=E_1,d=E_2+s^2,p=E_3+sE_2$ 展开到原来的三个根上，乘上公共分母，逐单项同独立分子比较。共 **2,586 组**，包括重复点、空表和多至 10 点，835 组完整多项式非零，最多 9 项。
- 155 对改变了基边有序表，124 对中至少一条旧轴在新基上真的是两个或更多轴的和。128 对有相容项的输入都核对了固定锚门槛与不指定锚的门槛。无需再加点、再加一个、再加两个分别为 2、9、117 对。
- 两端族另核对 129 组压缩读数，其中 111 组另算不压缩系数，108 组与[一次变分](tangent.md)核对，45 组直接算拼接后的胞腔分子。几类有交叠。长例取 11 与 300 段，300 段对应 2,448 个顶点，原参数 1,210，约去接头后为 10。它们只检验这一族的接合等式。

## Lean 覆盖

[九个文件](../Lean/)共 55 条声明，在主工程执行 `python -B verify.py --replay` 复核。[索引](../checks/proofs.tsv)可按 `FifteenResidue` 过滤。

|文件|可单独检查的结论|
|---|---|
|[Root](../Lean/FifteenResidueRoot.lean) · [Grid](../Lean/FifteenResidueGrid.lean)|四根公式、单变量幂和、多重幂和|
|[Terms](../Lean/FifteenResidueTerms.lean) · [Forms](../Lean/FifteenResidueForms.lean)|按有限项表展开线性式和标记，证明顶次系数公式|
|[Balance](../Lean/FifteenResidueBalance.lean) · [Identity](../Lean/FifteenResidueIdentity.lean) · [Palette](../Lean/FifteenResiduePalette.lean)|允许整数半欧拉指数，以缺口偶性与 $h+k=R$ 为输入，证明 `unpinned` 及可唯一恢复|
|[Defect](../Lean/FifteenResidueDefect.lean)|给定非空表的最高项和实边基，证明最少点数。由分次假设得到原点准则与三步差。由间隔假设得到与锚门槛的关系|
|[Transport](../Lean/FifteenResidueTransport.lean)|双射保持每项时，换坐标前后求和和系数相同|

几何到代数的对应、KR 多项式性、接头实例和 Python 稀疏优化的正确性没有在这九个文件中形式化。项表验证与独立复算各有范围。
