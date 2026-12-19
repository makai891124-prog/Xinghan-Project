# 核验与来源

## 八项获平台验收的关联引理

以下各条同时有当时的接受记录和与[已核验模块索引](https://www.goldbach.tech/verified-imports.json)一致的文件摘要。原始提交回执及账户信息不随档案分发。点击题名查看公开研究台，点击模块名阅读本版源码。

| 研究台题目 | 本版 Lean 文件 | SHA-256 前 12 位 |
|---|---|---|
| [稀疏命中图样的低次插值](https://www.goldbach.tech/?lemma=L-goldbach-hpi18v-pattern-degree) | [Hpi18vPatternDegree](lean/Conjectures/Goldbach/Hpi18vPatternDegree.lean) | 8edd9aa3b68b |
| [预算内小见证](https://www.goldbach.tech/?lemma=L-goldbach-hpk18v-small-witness) | [Hpk18vSmallWitness](lean/Conjectures/Goldbach/Hpk18vSmallWitness.lean) | c11517a723b2 |
| [树形局部表拼接](https://www.goldbach.tech/?lemma=L-goldbach-hpl18v-tree-counts) | [Hpl18vTreeCounts](lean/Conjectures/Goldbach/Hpl18vTreeCounts.lean) | a0ba9cf55afc |
| [投影矩阵的秩判据](https://www.goldbach.tech/?lemma=L-goldbach-hpo18m-projection-rank) | [Hpo18mProjectionRank](lean/Hpo18mProjectionRank.lean) | 173cc7ac9582 |
| [符号冲突的短奇证书](https://www.goldbach.tech/?lemma=L-goldbach-hpq18m-sign-conflict) | [Hpq18mSignConflict](lean/Hpq18mSignConflict.lean) | 35cb175d904b |
| [平均预算下的两点混合](https://www.goldbach.tech/?lemma=L-goldbach-hpr18a-order-mixture) | [Hpr18aOrderMixture](lean/Hpr18aOrderMixture.lean) | c4da2433952a |
| [最小加权奇证书与顶点势对偶](https://www.goldbach.tech/?lemma=L-goldbach-hpq18m-sign-price) | [Hpq18mSignPrice](lean/Hpq18mSignPrice.lean) | 25f555ba1caa |
| [对称二次型中的符号预算](https://www.goldbach.tech/?lemma=L-goldbach-hpx24m-sign-budget) | [Hpx24mSignBudget](lean/Hpx24mSignBudget.lean) | 16d56af88de0 |

主问题的[题面记录](targets.json)列明量词和导入范围。独立的 [Reduction](lean/Reduction.lean) 与 [HardBridge](lean/HardBridge.lean) 将题面作为待研究的命题，检查其等价归约。没有把未证陈述设为公理。上述八项的验收范围不涵盖两个主问题。

## 直接使用的其他已验证模块

以下模块来自社区，仅按依赖列出。全部 16 份平台文件的完整 SHA-256 在 [manifest.json](manifest.json) 的 prior_verified 中，索引快照包含 85,902 项。其他未获验收的本地任务解答及其回执没有收入。第三方公开答案的归属以[上游项目](https://github.com/CGandGameEngineLearner/goldbach-proofs)为准。

- [Bollobas1965TwoFamiliesInequality](lean/Conjectures/Goldbach/Bollobas1965TwoFamiliesInequality.lean)
- [Hpx24mSignCut](lean/Conjectures/Goldbach/Hpx24mSignCut.lean)
- [Hpz52aCompress](lean/Conjectures/Goldbach/Hpz52aCompress.lean)
- [Hpi18vProjection](lean/Conjectures/Goldbach/Hpi18vProjection.lean)
- [Hpz57mRows](lean/Conjectures/Goldbach/Hpz57mRows.lean)
- [Hpz68aOverlap](lean/Conjectures/Goldbach/Hpz68aOverlap.lean)
- [Hpz68mConditional](lean/Conjectures/Goldbach/Hpz68mConditional.lean)
- [Hpz79sBudget](lean/Conjectures/Goldbach/Hpz79sBudget.lean)

## 来源与许可

- [题库源文件与题面](https://github.com/CGandGameEngineLearner/goldbach-proofs)沿用[上游 Apache 2.0 许可](LICENSE-upstream.txt)。中心带附录使用 [The Formal Conjectures Authors](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/Arxiv/2612.11603/CentralBinomialGcd.lean) 的陈述。改写范围见[文件开头](even-band/CentralBand.lean)。
- [星汉原始模块](LICENSE-Xinghan.txt)、[DAS 可区分性基础](LICENSE-DAS-Foundations.txt)和[第 14 轮复用文件](r14LICENSE.txt)保留相应 MIT 许可。[第 26 轮的 27 库逐项记录](r26transfer.md)、[对象编号](r26refs.json)及[后续对照](r27refs.json)区分直接导入、方法启发与外部定理。
- [Anthropic formal-math](https://github.com/anthropics/formal-math) 中的 Zeta23 相关材料保留 [Apache 2.0](r20LICENSE.txt) 和 [NOTICE](r20NOTICE.txt)，详见[迁移说明](r20transfer.md)。[OpenAI 算术张量几何预印本](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex)只在明示条件下用于[三端推论](r27shape.md)。两者都未提供这里欠缺的逐中心估计。
- 原创软件与文稿沿用[仓库许可说明](../LICENSE-DOCS.md)。论文、上游源码和原始数据的引用不改变其权属。所有外部数学主张以相应文章版本、假设和勘误为准。

## 整理记录

公开版保留各轮独立的研究内容并合并重复依赖。审计入口删除了与未验收任务版本对应的查询。第 11 轮的 Seven 模块在公开版采用 SevenFrame 名称，以便与第 6 轮的 Seven 共存。第 9 轮的加权列估计改名为 Xinghan.Force.weighted_column，避免与第 21 轮的同名图论引理冲突。第 28 轮附录修正了归纳上下文、不可见变量及一个求和恒等式的调用。上述调整均不改变结论。
