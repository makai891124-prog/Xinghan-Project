# 工具迁移与信任边界

2026 年 12 月 19 日，复查了 [Anthropic 官方形式数学目录](https://github.com/anthropics/formal-math) 与[零点项目说明](https://www.anthropic.com/research/riemann-zeta)。本轮 Git blob、上轮公开账号可见的 27 个仓库及实际引用文件列在 [r21refs.json](r21refs.json)。按任务相关度选用，没有对 27 个仓库逐一构建。

## 1　实际用到的代码

* [星汉计划](https://github.com/makai891124-prog/Xinghan-Project) 的观测与接续问题在本轮被写成两种明确的有限结构。一种统计给定原答案后的不同新答案数。另一种取真实整除列对已有列空间的商，观测不能区分的贡献在商中相同。两者归约不同，见[度量稿](r21metric.md)及[秩稿](r21rank.md)。
* [个人 M03](https://github.com/makai891124-prog/das-mathpy-universal-toolkit/blob/main/lean/M03_FourierBooleanInfo.lean) 的三轴 Walsh 正交在已有 ThirdOrder 中被直接使用。本轮在 [FibreKernel](lean/FibreKernel.lean) 中重新实现不等命中率的有限轴正交、范数和再现。目标属于某个低次数空间，并不保证展开后使用的每列都能付费。由[个人核验档案](https://github.com/makai891124-prog/goldbach-verified-lean4-proofs)和已核验的低次模块 Hpi18vPatternDegree 对照上述区别。低次数引理也经 Force 系列的依赖链进入本轮公理审计。
* 从 [Zeta23 初等梅滕斯文件](https://github.com/anthropics/formal-math/blob/main/zeta23/Zeta23/FromPNTPlus/Mertens.lean) 移植的 ElementaryMertens 和 BandMass 沿用上轮已编译版本。原始出处 PrimeNumberTheoremAnd、Anthropic 修改与本地适配记录见[上轮说明](r20transfer.md)、[许可](r20LICENSE.txt)及[署名](r20NOTICE.txt)。本轮小预算第 2 节使用带内权质量上界。没有从黎曼 ζ 函数的零点比例推论出 Dirichlet 特征的局部 GRH。
* 从 [官方 Hpz52aCompress](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Goldbach/Hpz52aCompress.lean) 取得原字节，在 [84,413 项核验索引](https://www.goldbach.tech/verified-imports.json) 检查 SHA-256 后按 Lean 4.36.0 本地编译。[PriceRank](lean/PriceRank.lean) 直接调用。给任意实系数、有限列和有限个读数、任意非负线性单位费用，可保留不超过读数个数的列，保持全部读数与留下列的符号，不增加线性绝对费用。它没有对列长设限，也没有把截断价变成线性价。
* 对照了 [Hpz53aForbidden](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Goldbach/Hpz53aForbidden.lean) 等四个禁集、混合和传递模块。可复用的思路是把坏模式的所有后继一起计费。此处尚需任意实系数的误差控制，在 [PriceRepair](lean/PriceRepair.lean) 中单独证明。没有冒用这些模块提供素数分布。

## 2　外部解析输入

[Maynard 定理 1.2](https://arxiv.org/pdf/2006.08250#page=3) 允许先指定前两因子上的剩余类，再指定与之相容的第三因子扩张。关键在于第一层的 N 类无需依赖第三因子。[四分之一稿](r21quarter.md)第 3 节明列余量。[多线性权的分布结果](https://arxiv.org/pdf/2611.29075) 和 [Harman 筛改进](https://arxiv.org/pdf/2602.20917) 中检索到的固定剩余类估计没有直接替换这个量词。[普通分布定理](https://arxiv.org/pdf/2006.07088#page=1) 与[线性筛输入](https://www.suzuyu1729.com/notes/NagoyaSeminar2022/RosserIwaniec.pdf#page=98)用于带余量的截断。其他解析输入见[实零稿](r21red.md)、[路径稿](r21hard.md)和相应往轮稿中的原文链接。

## 3　核验状态

按用户要求使用官方 [CLI](https://github.com/Goldbach-Proofs/goldbach-proofs-cli) 核对题面、目录与允许的导入。窗口题的量词是对每个 j 和每个下限存在一个中心和权。排除其存在需要对某个 j 排除一切足够大合格中心上的所有合法权。局部 GRH 只涉及整除中心的导子。两题不收分段贡献。包中存有题面和研究归约，未取得这两题的裁决。没有上传未完成证明，也没有推送公开分支。
