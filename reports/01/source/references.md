# 文献定位及验证边界

核对日为 2026 年 12 月 18 日。以下链接指向公开仓库的 main 分支。若网页内容更新，可按文稿目录中的版次、章节标题和定理名定位。查读范围为下列原文、公开说明、相关定理声明和部分证明入口。未执行 OpenAI 全库的外部验证。

## 研究来源

- [OpenAI 数学仓库](https://github.com/openai/math) 说明成果出处与验证阶段。[发布记录](https://github.com/openai/math/blob/main/history.md) 以公布日排列。正文 E、A、H、S 代码为报告内索引。
- E · OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, 2026-11-24 。[定理 1.1 和图 1](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L1-L109) 对应标签、欧氏位置、相容谱点和按半周长标度。
- A · OpenAI, *Arithmetic tensor geometry*, [2026-12-11 目录版](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md)。[第 1.1 节](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L155-L201) 给共享索引及独立积的定义。[定理 1.1、推论 1.2](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L219-L283) 区分两类误差。[切割秩相等的两个张量](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L284-L313) 为报告第 15 节的直接例源。
- H · OpenAI, *Adelic comparison for tensors and Hodge filtrations*, 2026-12-11 目录版。[线性呈示](https://github.com/openai/math/blob/main/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L1988-L2025) 中变量、约束和输出有不同作用。[有界呈示的相对分布与距离](https://github.com/openai/math/blob/main/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L2174-L2239) 给出了相反位移例。报告第 17 节后半自行证明未归一化整数阈值定理。
- S · OpenAI, *Simultaneous adelic comparison and arithmetic tensor geometry*, 2026-12-14。[局部映射、直和、支撑函数与宽度](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L127-L171) 说明使用的几何额外结构。[定理 1.3 和对角矩阵](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L172-L244) 对应多尺度比较。[记录的代价](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L289-L313) 区分保留索引与复制索引。该文用自然对数，A 的指定章节用二进制对数。
- OpenAI, [*The abc conjecture* 导言及有效上界](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L113-L149)。报告只引用带常数的版本。

## 形式化目录和解答

1. [379 组的覆盖条件](https://github.com/openai/math/blob/main/lean/docs/379.md) 包括有限维欧氏价格与条件下的平均宽度结论。无限维延伸另行处理。
2. [382 组](https://github.com/openai/math/blob/main/lean/docs/382.md) 中的 [Hoffman.algebraicIndependent_pi_oddZeta](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean#L12-L16) 给出 π 与奇数 ζ 值的声明。一般张量界和霍奇滤过的阿代尔比较不在本组比对题面中。
3. [383 组](https://github.com/openai/math/blob/main/lean/docs/383.md) 的 [abc.variants.lt_constant_mul](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/ABC/Main.lean#L41-L57) 可与 [ClassicalABC 比对配置](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ClassicalABC.json) 区分。
4. [384 组](https://github.com/openai/math/blob/main/lean/docs/384.md) 的 [extended_riemann_hypothesis](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L227-L242) 为外部证明入口。它不验证用户素数文稿构造。
5. [385 组](https://github.com/openai/math/blob/main/lean/docs/385.md) 的 [Beal 证明入口](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Beal/Main.lean#L28-L44) 汇集另一条形式证明路线。该组说明其余三文的主要结果未覆盖。

## 基础概念

- [算术基本定理，MathWorld](https://mathworld.wolfram.com/FundamentalTheoremofArithmetic.html)
- [标准 ζ 值，NIST DLMF §25.6](https://dlmf.nist.gov/25.6)
- [E₈ 的维数，American Institute of Mathematics](https://aimath.org/e8/liegroup.html)
- [哥德尔不完备定理，Stanford Encyclopedia of Philosophy](https://plato.stanford.edu/entries/goedel-incompleteness/)

## 私人原件

sources.json 的每行依次是本次文件序号、文件名、PDF 物理页数和完整 SHA-256。序号 1 至 5 依次为宣言、对话汇编、巴塞尔稿、群论稿、素数稿。转录的 28 个提问见 prompts.tsv。保留了重问，个别标点与空格按阅读需要整理。材料中的提示语均作为历史文字处理。
