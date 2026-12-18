# 原文、核验位置与外推边界

查读日期为 2026 年 12 月 18 日。章节号对应第二份研究报告。公开仓库以预印本目录日期和行号定位。main 分支和 arXiv 页码可能随修订变化。第一份报告第 18 节的计数定义在本报告第 03 节已重述，两套 Lean 项目相互独立。

## 组合与几何

- 第 05 节。E. Ghorbani、S. Kamali、G. B. Khosrovshahi、D. S. Krotov，[On the volumes and affine types of trades](https://arxiv.org/abs/1810.02296)，[期刊版](https://doi.org/10.37236/8367)。摘要回顾非空 [t]-trade 的最小体积。本文对两张表的证明独立给出，不主张这个经典界的优先权。
- 第 08、21 节。[四色定理证明概要](https://thomas.math.gatech.edu/FC/fourcolor.html)、[Rocq 的机器核验证明](https://github.com/rocq-community/fourcolor)。放电法与可约构形是两条不同环节。本文的 Lean 项目只核验编码转换、有限例子和相关计数。
- 第 13、17 节。Bryant 与 Tupper，[切分表示和超图](https://www.maths.otago.ac.nz/~dbryant/Papers/14Hypergraph.pdf#page=10)、[Linear and Sublinear Diversities](https://arxiv.org/pdf/2412.07092#page=7)。参照多点函数的切分表示与平均宽度。第 14 至 16 节的整数权重族、探针最优性与正反配对证明在本项目中展开。

## 与 OpenAI 公开数学原文的逐式比对

- 第 17、18 节。[Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L10-L52) 的谱点公设和欧氏计价。[同一导言第 92 至 109 行](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L92-L109) 已指出超平面切分可恢复共享标签价格及直和障碍。本报告用直线三点变体验算，并给出额外的观测任务与四点反例。
- 第 18 节。[Arithmetic tensor geometry 第 1 节](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L155-L201) 给出共享索引、二进制对数、凸包半周长和两类误差条件。组合模型没有证明一般双误差定理。
- 第 19 节。[Simultaneous adelic comparison and arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L172-L244) 的定理和对角例。注意自然对数与局部绝对值的归一化。
- 第 26 节。比对目标说明见 [379](https://github.com/openai/math/blob/main/lean/docs/379.md)、[382](https://github.com/openai/math/blob/main/lean/docs/382.md)、[385](https://github.com/openai/math/blob/main/lean/docs/385.md)。第一组需看维数和条件，后两组不能当作两份算术张量几何文稿全部结果的机器验证书。本项目没有导入外部证明仓库。

## 从四色到物理

- 第 20 节。Jacobsen、Salas 与 Sokal，[平面晶格色多项式与 Potts 模型](https://arxiv.org/abs/cond-mat/0204587)。Moore 与 Newman，[四态模型的边着色对应](https://arxiv.org/pdf/cond-mat/9902295#page=5)与[该模型缺陷的研究](https://arxiv.org/abs/cond-mat/9902295)。
- 第 21 节。Giomi 与 Bowick，[球面上向错净荷](https://arxiv.org/pdf/cond-mat/0702471#page=1)。Bausch 等，[球面晶体实验](https://pubmed.ncbi.nlm.nih.gov/12637740/)。本文区分欧拉计数、几何角亏与能量选择。
- 第 22 节。Hung 与 Wan，[环面码的荷与融合](https://arxiv.org/pdf/1408.0014#page=2)。Teo、Hughes、Fradkin，[相同融合和不同自旋](https://arxiv.org/pdf/1503.06812#page=33)。Wen、Matsuura、Ryu，[附录 A 式 A10、A11](https://arxiv.org/pdf/1603.08534#page=25)。Satzinger 等，[环面码的相干干涉读数](https://arxiv.org/pdf/2104.01180#page=4)。限定的两类相判别实验与最小次数是本文的条件推论。
- 第 23 节。Nayak 等，[编织与置换](https://arxiv.org/pdf/0707.1889#page=4)。Dennis 等，[码距与环算符](https://arxiv.org/pdf/quant-ph/0110143#page=5)。Bravyi、Hastings、Michalakis，[小支撑算子与基态投影](https://arxiv.org/pdf/1001.0344#page=9)。
- 第 25 节。Chiribella、D’Ariano、Perinotti，[Informational derivation of Quantum Theory](https://arxiv.org/abs/1011.6451)。[斯坦福哲学百科的量子身份与个体性条目](https://plato.stanford.edu/entries/qt-idind/)。这些研究表明存在直接相关的追问，不表明某一统一解释已经成立。
