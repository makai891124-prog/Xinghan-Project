# 公开工具的来源与作用

[本轮清单](r25refs.json)重列 [个人账户](https://github.com/makai891124-prog) 中可见的 27 个项目，保留[前一轮的文件记录](r24refs.json)。本轮选用与两题有直接数学接口的材料。未把全部仓库装入运行环境，也未把其余模拟与工程项目作为证明的前提。

* [星汉计划](https://github.com/makai891124-prog/Xinghan-Project)与[区别性基础](https://github.com/makai891124-prog/das-distinction-foundations)中的观测复用在[二元实验](r25tensor.md)中有直接检验。轴可以重复，已分开的世界不会因再次读取同一静态轴被进一步区分。数论中同一轴可以关联许多行，但同一条真行的能量不能重复领取。
* [M04](https://github.com/makai891124-prog/das-mathpy-universal-toolkit/blob/main/lean/M04_ConvexDualityPolytope.lean)的转置恒等式提供消去列的思路。[大中心](r25case.md)三套整数对偶系数的正交检验、[八行取等分类](r25rigid.md)中反推每个合法列的有符号次数，分别用到了正向和逆向。没有把整数线性规划定理直接套在实二次型上。
* [M03](https://github.com/makai891124-prog/das-mathpy-universal-toolkit/blob/main/lean/M03_FourierBooleanInfo.lean)的正交字符用于区分奇偶与标签支持。[已核验的低次插值工作](https://github.com/makai891124-prog/goldbach-verified-lean4-proofs)仍需[额外的乘积预算条件](lean/Portal.lean)。例如大中心三轴间的任一二次列都已超预算。这解释了只剩一次列时，对偶法为何有效，也解释了为何不能用二次插值任意调节这三行。有关 M05 稳定性和 M07 记忆碰撞的适用条件，见[前轮](r24transfer.md)。

本轮记录的 [verified-imports](https://www.goldbach.tech/verified-imports.json) 快照有 85,457 项，对 11 个候选文件取得源码与 Git 对象号，另一个 Hpz74vHoles 未取到，不作引用。新增直接使用的 [Hpz68mConditional](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Goldbach/Hpz68mConditional.lean) 要求每轴概率严格介于零一之间、信号增益为正且全部有理。本轮在 [TensorPrice](lean/TensorPrice.lean) 中验证了这些条件并调用原定理。打包器按原文件字节对照索引的 SHA-256，检查包内所有题库依赖。

## Anthropic 形式数学库

复查 [官方源码目录](https://github.com/anthropics/formal-math) 与 [ζ 函数研究说明](https://www.anthropic.com/research/riemann-zeta)，README 对象号为 21c51be7e9ba369f673b7c296974a3b1c3870602。当前目录列出六个项目。另见[费马大定理工作说明](https://www.anthropic.com/research/formalizing-fermats-last-theorem)。本轮从下列接口提取数学方法，未把整个独立的 Lean 工程直接导入官方题库。

1. [Zeta23 的 Mertens.lean](https://github.com/anthropics/formal-math/blob/main/zeta23/Zeta23/FromPNTPlus/Mertens.lean)给出冯·芒戈尔特函数的除数和与加权累积误差控制。沿用[已有移植记录](r20transfer.md)及[许可](r20LICENSE.txt)、[署名](r20NOTICE.txt)。差分用于价格区间的素数边际质量。控制单独一枚素数的分布仍然没有给定同一个中心 N 上补数与外素数的联合下界。
2. [Limit.lean](https://github.com/anthropics/formal-math/blob/main/isp-hilbert-spaces/Minimal/Limit.lean) 中的正交投影需要保持内积的嵌入。本轮在每个观测胞用带概率权的内积，把信号投到常数，残差与常数正交。按权的平方根缩放后才是通常内积。这里实际编译的有限恒等式来自 Hpz68mConditional，避免跨版本和无限维假设。不能在合并重复标签时忘记重数。
3. 平行四边形部分另用 [Bloom 与 Sisask 的三项等差数列上界](https://arxiv.org/abs/2309.02353)，在 Lean 中把极值量作为有限参数，渐近速度保留为纸笔外部输入。没有把文献的平均意义误作例外为空。
