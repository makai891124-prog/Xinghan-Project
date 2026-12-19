# 本轮工具沿用与原始引用

## 形式化工具

- 由[星汉计划](https://github.com/makai891124-prog/Xinghan-Project)的单元复用区分两种计价。保持同一行集并追加列时，用 [Calibration](lean/Calibration.lean) 的残差标定。允许独立复制并观察全部乘积时，最优能量可乘。个人 [M03](https://github.com/makai891124-prog/das-mathpy-universal-toolkit/blob/main/lean/M03_FourierBooleanInfo.lean) 的正交分解在先前 ThirdOrder 中直接使用，沿 [FibreKernel](lean/FibreKernel.lean) 的不等权推广，本轮另用 [ClipAdjoint](lean/ClipAdjoint.lean) 做子集反演。链中还保留了 [个人已核验证明库](https://github.com/makai891124-prog/goldbach-verified-lean4-proofs) 对应的低次插值研究。用到的模块逐项以原核验表为准。
- [上轮目录](r21refs.json)记录 27 个可见个人仓库和相关文件。本轮通过 GitHub 再查账号，可见清单与该目录相符。沿用[已有适配](r21transfer.md)，没有把所有仓库都编入本轮证明。低阶展开可把一行读数写成少轴项，不能保证轴的算术乘积在限额内。若 $x,y$ 各自允许但 $xy>\sqrt N$，连完整二次差分也缺一项。这正是[奇偶稿](r22red.md)的首个约束。
- 本轮从 [Hpi18vProjection](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Goldbach/Hpi18vProjection.lean) 取源码并直接编译，[ResidualPath](lean/ResidualPath.lean) 调用其实系数正规方程存在性。对照另外四个秩模块，未把它们误作夹角下界。[本轮 Git 文件记录](r22refs.json)列出相应 blob。[84,455 条已验证模块](https://www.goldbach.tech/verified-imports.json)快照中该投影模块的 SHA-256 为 68c32c555bd1e8041fa420d5defabfacb0b863655f4a22a8b670f9d39553f358。核验包清单比对实际导入的 Conjectures 依赖。
- 重新检索了 [Anthropic 的形式化数学项目](https://github.com/anthropics/formal-math)和 [FlashProve 公告](https://www.anthropic.com/research/progress-on-flashprove)，仓库首页的 Git 对象与上轮相同。实际沿用 [Zeta23 中的 Mertens 估计](https://github.com/anthropics/formal-math/blob/main/zeta23/Zeta23/FromPNTPlus/Mertens.lean)在[既有移植](r20transfer.md)中形成的带内质量上界，见[许可](r20LICENSE.txt)、[署名](r20NOTICE.txt)。这里将每个下闭列的对数按各素因子拆开，控制相对窄带误差，并在按段截断时控制每段质量。对照 Hilbert 空间中的投影与极限代码，另写了[有限矩阵的谱判别](r22ridge.md)。没有从工具公告推断新的素数分布定理。

## 分布输入

[普通分布估计](https://arxiv.org/pdf/2006.07088#page=1)、[Maynard 定理 1.2](https://arxiv.org/pdf/2006.08250#page=3)的因子余量与适用范围见[条件估计](r22mask.md)和[证书复核](r21audit.md)。[Sedunova 命题 1.3](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.1098.pdf#page=4)用于[奇偶稿](r22red.md)的导子分组估计。以上是纸笔引用，均未在本轮用 Lean 证明。特别是 ζ 零点结果没有被代作题中每个原始 Dirichlet 特征的局部 GRH。

## 官方流程

官方 [CLI](https://github.com/Goldbach-Proofs/goldbach-proofs-cli) 的 prepare 与 catalogue-status 给出两个目标的冻结原文和状态。已在核验包中同时保留这两个题面的本地归约和原文。窗口题量词为每个 j、K 都存在满足全部条件的 N 和权。若走反驳路线，仅需某个固定 j 和阈值以上排除全部合格 N。平行四边形题要求全称等价。两题均不接收局部片段。未提交、推送或发起公开 PR。
