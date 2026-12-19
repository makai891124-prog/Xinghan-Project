# 外部项目和核验模块的用法

## 从个人项目到这次计算

检索 [makai891124-prog](https://github.com/makai891124-prog) 后按仓库名与[既有列表](r21refs.json)比对，可见 27 个仓库与前录一致。[本次列表和 Git 对象号](r23refs.json)记录直接对照对象。这里只选与目标有具体接口的内容。没有运行用户账户下所有程序。

* [星汉计划](https://github.com/makai891124-prog/Xinghan-Project) 中，同一段历史能否复用，取决于追加另一操作后读数是否仍相同。[校准行证明](r23anchor.md)把它变成有限个零一测试。加入一条所有旧列都读零的行即足够。若还允许三种重复次数，可以恢复残差投影。
* [数学工具库 M03](https://github.com/makai891124-prog/das-mathpy-universal-toolkit/blob/main/lean/M03_FourierBooleanInfo.lean) 的正交思路和已有 [FibreKernel](lean/FibreKernel.lean) 的非等重扩展，在本轮化为[二阶和的两种有符号五行读法](r23finite.md)。用真实重数加权后，两条恒等式测同一目标，重新调旧权的成本由旧 Gram 矩阵指定。它们可判定组合立方体上哪些奇偶差分必须消失。补数分解中素因子总数的奇偶，尤其看不见的因子，仍要依赖[真正二、三、四因子层](r22red.md)的分布。
* [已验证成果存档](https://github.com/makai891124-prog/goldbach-verified-lean4-proofs)对应的低阶插值，按官方模块 [Hpi18vPatternDegree](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Goldbach/Hpi18vPatternDegree.lean) 调用。新增 [Portal.switch](lean/Portal.lean) 同时核对次数和实际乘积费用。 [LayerMoment](lean/LayerMoment.lean) 新增调用 [Hpz57mRows](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Goldbach/Hpz57mRows.lean) 的有限正交族估计，源码 SHA-256 为 50972f014c3ac739163b8550805accecbe55c933ac4e1e475520ed418f3bad29。按 [verified-imports](https://www.goldbach.tech/verified-imports.json) 的 84,712 项快照逐项比对归档中的 Conjectures 依赖。其余 7 份候选模块只作对照。没有将已验证引理视为冻结题的结论。

## Anthropic 公开系列

重新核对 [formal-math](https://github.com/anthropics/formal-math) 的 6 个项目和 [FlashProve 进展](https://www.anthropic.com/research/progress-on-flashprove)。后者关于验证协议，没有提供所需的逐中心分布估计。对这次问题可操作的内容有两项。

1. [Zeta23 的 Mertens 源码](https://github.com/anthropics/formal-math/blob/main/zeta23/Zeta23/FromPNTPlus/Mertens.lean) 中 sum_mangoldt_div_eq_log 与 E₁Λ.bounded' 沿用[既有移植](r20transfer.md)，见[许可](r20LICENSE.txt)、[署名](r20NOTICE.txt)。以两端相减控制窄价带的质量。对素数倒数和的精细渐近还需要分部求和等纸笔步骤。上游文件只就 Mangoldt 加权形式给出这些定理。
2. [Hilbert 空间 Limit 文件](https://github.com/anthropics/formal-math/blob/main/isp-hilbert-spaces/Minimal/Limit.lean) 的 inner_sub_proj、norm_sub_proj_le、norm_proj_eq 以等距嵌入为前提。对应有限空间，先扣除旧列张成的空间，才对新增方向定价。实际整除列有相关性，不能把原始列矩阵直接当作等距嵌入。本轮用实有限矩阵另写 [CriticalBlock](lean/CriticalBlock.lean) 和 [Anchor](lean/Anchor.lean)。没有在冻结题目录导入跨版本的上游工程。

## 外部解析输入

[随机关闭稿](r23thin.md)中，真实粗糙行的供给沿用[前稿](r20extra.md)对 [Maynard](https://arxiv.org/pdf/2006.08250#page=3) 分布定理的应用。矩阵抽样只用 [Tropp 定理 1.1](https://arxiv.org/pdf/1004.4389#page=3) 的下尾。[强实零分析](r23red.md)用 [Matomäki 与 Merikoski 的平滑式](https://arxiv.org/pdf/2112.11412#page=6) 两个区间的差。[素数图短区间估计](r23hard.md)用 [Matomäki 等的定理 1.1](https://arxiv.org/pdf/2411.05770#page=4) 选择好块。具体条件与例外集都在各稿中单列。这些分析性推导尚无整段 Lean 核验。