# 读 Gemini 评价时需要分开的几件事

本轮按公开版本核对到 2026 年 12 月 30 日。预印本、作者的运行报告、平台记录和本项目亲自复编的结果分开记录。这里没有认领 Heawood 等价、平面上的路径无关性或分歧覆盖公式的优先权。

## 哪些桥梁确实已经搭好

| 线索 | 可用的结论 | 对当前目标的限制 |
|---|---|---|
| 线性时间算法 | Inoue、Kawarabayashi、Miyashita、Mohar、Thomassen、Thorup 在[第一篇工作](https://arxiv.org/abs/2603.24880)给出近线性算法和大量互不接触的可约构型或障碍环。[NII 获奖公告](https://www.nii.ac.jp/en/news/release/2026/1113.html)确认 FOCS 2026 最佳论文奖。[后续预印本](https://arxiv.org/abs/2610.39753)给出线性时间算法。 | 运行时间衡量随顶点数增长的成本。构型的正确性与不可避免性仍须证明。 |
| Lean 4 移植 | [Barish 指导的项目](https://github.com/RBarish-UTokyo/FourColorTheorem-Lean4/tree/20fa34599f5189dd569d96dd22f306c94ab1c446)报告了内核检查和 Palomar 流程演练，保留了 633 个构型的核验。 | 内核可核验、获得正式注册和免构型分类是三件不同的事。这里只使用其有限图、平面、离散化等模块。 |
| 缩小构型族 | [Gomila、Romik、Steinberger 的 MathBB 记录](https://mathbb.app/arenas/configuration-families-certifying-the-four-color-theorem/submission/42)提供一组 615 个构型及证书。 | 这是特定 RSST 规则下可复核的提交。这个数字无从给出所有证明方法的下界。 |
| Heawood 与 Tait | [Lerner 的整理](https://arxiv.org/abs/2411.15992)讨论了平面三次图的二值顶点符号及模 3 方程。 | 线性零解总存在，要求每个顶点都非零才是本题。这是本目录接入 Lean 的路线。 |
| 叉积与二叉树 | [Bowlin 与 Brin](https://arxiv.org/abs/1301.3984)讨论树对、旋转与着色。[Cooper、Rowland 与 Zeilberger](https://arxiv.org/abs/1006.1324)给出几类树对的共同解析词计数和归约。 | 对固定叶序的两棵树要同时保证内节点乘积不消失。四元数的结合性可以比较最后的符号，不能保证沿途的叉积全都非零。 |
| 小覆盖 | [Choi 和 Kim](https://arxiv.org/abs/2610.29131)证明了一般小覆盖的存在，并证明至多五值的特征函数命题与四色定理等价。 | 允许七个非零向量的构造还需要一个控制取值数的步骤。 |
| 彭罗斯同调 | [2607.01632v2](https://arxiv.org/abs/2607.01632v2)构造带分次的同调并恢复相应多项式的特化。 | 交错和可能相消。要用它证明着色存在，还得证明有关计数在目标图上严格为正。 |
| 规范场论与可约性 | [Baldridge 与 McCarty](https://arxiv.org/abs/2412.18558)研究从规范场论寻找可约性，涉及 Birkhoff 菱形。 | 局部可约不能代替全图必然遇到可约结构的证明。 |

## 一个会把推理方向完全颠倒的误读

记 $t(K)$ 为 Tait 着色数。Kronheimer 与 Mrowka 的[原工作](https://arxiv.org/abs/1508.07205)得到无桥情形的同调非零性。请同时看[变形论文第 1–2 页](https://arxiv.org/pdf/1710.05002#page=2)的猜想 1.1、定理 1.2、推论 1.3。那里有两个对象。

- 对平面网，**带局部系数的变形对象**在系数环上的秩等于 $t(K)$。
- **未变形对象**给出的无条件关系是 $\dim J^\sharp(K)\ge t(K)$。其维数为正时，右边仍可为零。因此不能把这两个结论拼成所求证明。

[十二面体草稿第 1 页](https://hexagonmath.org/pdf/2611.00021v2#page=1)提出普通维数为 64、着色数为 60 的候选情形。前言说明正文由 AI 生成且尚未经人类专家审查。本项目没有把 64 当作已确证的数，也没有假定普通维数恒等于着色数。

## 哪些延伸还要给出自己的证明

- 若反铁磁能量定义为同色边的条数，有限图上的色多项式值就是零温配分函数。每个合法赋值贡献 1，每个有冲突的赋值在极限中贡献 0。把同一个数改写成精确张量收缩并不会自动给出它大于零。带严格误差界的近似证书只有在下界确实大于零时才可使用。
- 星汉已有的[四元素域标记与同步读数](../../reductions/2026/gln_boundary/PROOF.md)给出边界检测工具。本目录先用群加法记录色差，再让三阶单位作用于非零色差。两条路线都留下了存在性要求。不能先选一份未知的相容状态，再用它产生一个非零检测量，并以此声称找到了相容状态。
- 线性算法、纯内核验证与简短结构证明回答不同问题。特定形式系统中的加速现象不能推出四色定理本身必须有很长的证明。一个新的平面证明也不能自动推出非平面图的流猜想、图子式结论或物理系统的相变规律。

## 更高次数的边着色与三色路径

Jiang、Ma、Shi 在 [2026 年 12 月 27 日的预印本](https://arxiv.org/abs/2612.43924)中提出了 Seymour 平面 $r$ 图猜想的证明。其[第 3 节](https://arxiv.org/pdf/2612.43924#page=7)用 $r\ge 8$ 逼出适合交换的重边结构，并降到较小的 $r$。三次图的结论已作为基础情形使用。[第 4 节](https://arxiv.org/pdf/2612.43924#page=9)的有向图换色引理允许一条指定端点的路在换色后只用至多三种颜色。这里的[修复步骤](SPANNING.md)需要一条只走指定两色的路。六点例子说明一般三色图上不能无条件再少一种。论文结论没有作为本项目的前提。

## 两棵树与可逆矩阵

[Cooper、Rowland 与 Zeilberger](https://arxiv.org/pdf/1006.1324#page=10) 的定理 12、13 处理了与梳状树、单次转弯树配对的情形。[Bowlin 与 Brin](https://arxiv.org/abs/1301.3984) 从树对和带符号的旋转研究四色问题。[本项目的树对推导](TREES.md) 给出了方向换算、错接时的显式阻塞和带端点条件的拼接规则。这里没有主张基础的树对表述或这些树族的可着色性是新发现。

Wang 与 Yang 的[预印本](https://hexagonmath.org/pdf/2612.08926v1#page=1)研究一个矩阵能否把每个坐标均非零的某个向量送到另一个这样的向量。文中所述一般结论要求域大小至少为 4。本项目开关的域只有三个元素。两色位给出的四种顶点颜色，与方向换算中三个元素的域承担不同工作。不可把前者的大小代入后者的引理。

## 代码的来源边界

源代码锁在 [source-lock.json](source-lock.json)，上游提交为 `20fa34599f5189dd569d96dd22f306c94ab1c446`。构建使用 Lean `4.35.0-rc2`，锁定的 Mathlib 提交为 `065356127b1dc0016f66b7283ce0ce2c4055aa55`。上游保留 [Apache-2.0](https://github.com/RBarish-UTokyo/FourColorTheorem-Lean4/blob/20fa34599f5189dd569d96dd22f306c94ab1c446/LICENSE)、[NOTICE](https://github.com/RBarish-UTokyo/FourColorTheorem-Lean4/blob/20fa34599f5189dd569d96dd22f306c94ab1c446/NOTICE) 和原 [Coq/Rocq 工程](https://github.com/coq-community/fourcolor) 的 CeCILL-B 说明。复核脚本把这些文件一并写入工作目录。本目录的原创代码依[星汉项目许可](../../LICENSE)分发。

本目录多张实验用图由 [Brinkmann 与 McKay 的 plantri 5.8](https://users.cecs.anu.edu.au/~bdm/plantri/) 找到。这里直接给出循环邻接数据和独立核对方法，没有分发生成器。有限实验用于排除过强断言，未进入一般命题的证明。
