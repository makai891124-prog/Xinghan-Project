# 开源资源如何进入本轮推导

在 [makai891124-prog](https://github.com/makai891124-prog) 的可见范围内，本轮重新列出 27 个仓库，与[上轮](r23refs.json)名单相同。[本轮记录](r24refs.json)给出核对文件的 Git 对象号。按题目筛选所需数学接口，没有安装、运行所有项目，也没有把私有稿件发往搜索服务。

## 个人研究工具

* [星汉计划](https://github.com/makai891124-prog/Xinghan-Project)的复用和追加观测在[计价稿](r24scale.md)里产生两种可区别的实验。固定末态时重复观测无增益。保留中间条件时，第二笔增益由剩余候选数决定。两种方法在 19,494 个中心上有精确的整数检验。
* [M03 的布尔傅里叶模块](https://github.com/makai891124-prog/das-mathpy-universal-toolkit/blob/main/lean/M03_FourierBooleanInfo.lean)的符号正交和[已有带重数版本](lean/FibreKernel.lean)用于区分块指示、按重数的奇偶与静态集合。[低次插值](https://github.com/makai891124-prog/goldbach-verified-lean4-proofs)已有[次数与乘积同时检查](lean/Portal.lean)。本次反向用于比较三阶价格矩中哪些乘积的总价可支付。低次本身不能保证这一点。
* [区别性基础](https://github.com/makai891124-prog/das-distinction-foundations)可把“哪对后继还看得见同一终点”作为观测。[Möbius 标架项目](https://github.com/makai891124-prog/das-mobius-forcing-confinement)涉及投影对偶与扭转。这里的数论 Möbius 函数与子集反演另有定义，两者不能互换。量子模拟、系统实现与通用代数项目没有提供本题要求的素数行下界，未作为证明前提。

* 再核对 [M04](https://github.com/makai891124-prog/das-mathpy-universal-toolkit/blob/main/lean/M04_ConvexDualityPolytope.lean) 的 dot_matVec_eq_dot_matTVec 与 primal_dual_zero_gap_optimal。前者的转置消元在[31 行证书](r24short.md)中精确变为 $X^\top y=0$。后者以整数线性规划的非负约束为前提，此处对实数平方损失改用加权 Cauchy。整数区间上的分支上界则用截断值 z 构造线性对偶证书，见 [Eighteen.box](lean/Eighteen.lean)。
* [M05](https://github.com/makai891124-prog/das-mathpy-universal-toolkit/blob/main/lean/M05_OperatorStabilityUlam.lean) 的 isometric_trajectory_linear_drift 要求自然数值伪度量和不扩张映射。[选轴稿](r24scale.md)的误差来自实对数，累计 k 次不交原价相加与联合价的差至多为 k+1 倍的一致误差，直接由三角不等式得出，无须假设每步等距。[M07](https://github.com/makai891124-prog/das-mathpy-universal-toolkit/blob/main/lean/M07_LogicSearchMemoryBarriers.lean) 的 memory_compression_forces_collision 保证有限压缩碰撞。[DirectPairs](lean/DirectPairs.lean) 另处理了具有指定重数的抽取。以上三项用于设计与核对，没有把其原命题当成更强结论直接导入。

## 题库与 Anthropic

从 [verified-imports](https://www.goldbach.tech/verified-imports.json) 85,051 项快照交叉核对归档内全部 Conjectures 源码摘要。本轮查阅 9 个候选模块。新增直接导入 [Hpz68aOverlap](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Goldbach/Hpz68aOverlap.lean)，其 SHA-256 为 938434e0249abb990ce89271eba5fdae5f03b1c5bb3e53c8bc97069c7380639f。这个命题要求完整周期和素数模数。它不能自动给出真实素数行上的频率，因此[完全图稿](r24direct.md)另从 [Vaughan 均值定理](https://personal.science.psu.edu/rcv4/571s25/Class571-06.pdf#page=48)中分离小导子。

重查 [Anthropic 正式仓库](https://github.com/anthropics/formal-math)，README 对象号 21c51be7e9ba369f673b7c296974a3b1c3870602。本次所见列出 zeta23、3sum-apsp、eth、vp-vnp、lattices、isp-hilbert-spaces 六项。检索到的 [费马大定理项目说明](https://www.anthropic.com/research/formalizing-fermats-last-theorem)也没有提供本题所需的逐中心奇偶分布估计。具体可迁移的有以下两种方法。

1. [Zeta23 的 Mertens 文件](https://github.com/anthropics/formal-math/blob/main/zeta23/Zeta23/FromPNTPlus/Mertens.lean)中 sum_mangoldt_div_eq_log 和 E₁Λ.bounded' 的[既有移植说明](r20transfer.md)、[许可](r20LICENSE.txt)、[署名](r20NOTICE.txt)均保留。窄价带质量用加权和两端相减估计，转为单素数倒数的分部求和及一致误差仍是纸笔步骤。
2. [Hilbert 空间的投影](https://github.com/anthropics/formal-math/blob/main/isp-hilbert-spaces/Minimal/Limit.lean)中 inner_sub_proj、norm_sub_proj_le 需要等距嵌入。这里同一列 pq 在两个局部系统各出现一次，直接折叠不等距。[谱稿第 3 节](r24star.md)先在小谱上补成等距映射，然后才取正交补。Birkhoff 分解和同序配对是另行在 Mathlib 实编的[有限比较](lean/OrderedModes.lean)。未将跨版本工程整体引入官方题目。

