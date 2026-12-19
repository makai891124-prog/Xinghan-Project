# 外部工具的迁移和实际边界

2026 年 12 月 19 日，按 GitHub 公开搜索结果对照了账号 makai891124-prog 可见的 27 个仓库名。清单与本轮实际读取的关键文件、Git blob 见 [r20refs.json](r20refs.json)。这是按关联度进行的代码检索，没有构建每个仓库。

## 1　可复用的输入

* [星汉计划](https://github.com/makai891124-prog/Xinghan-Project) 关心接续能否区分原本不可分的历史。本轮把“可见答案一样”和“下一步继续一样”写入树的递归，另区分重读、保留和符号抵消。
* [个人工具库 M03](https://github.com/makai891124-prog/das-mathpy-universal-toolkit/blob/main/lean/M03_FourierBooleanInfo.lean) 的三轴正交定理已用于 ThirdOrder。本轮 [QueryPrice](lean/QueryPrice.lean) 将需要的正交关系显示列为参数，允许换为任意有限样本上的线性泛函。低次插值可用来表示已选函数，不能制造当前样本上不存在的素数配套，亦不能保证展开后的每个乘积低于平方根。
* [个人核验档案](https://github.com/makai891124-prog/goldbach-verified-lean4-proofs) 供对照已有模块。[新索引中的 Hpz53vBridge](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Goldbach/Hpz53vBridge.lean) 要求多项不相交性，结论是置换下有限集合的基数恒等式。两端读法有交集，需要加半权，因此本轮自行证明双端计数，未把上述定理当作分布估计。
* 复查 [Anthropic 形式数学目录](https://github.com/anthropics/formal-math)，从 [Zeta23](https://github.com/anthropics/formal-math/tree/main/zeta23) 取得有显式常数的初等估计。题目要求同一个 N 的剩余类误差，零点比例估计不蕴含该条件。更小的工具反而能直接用于本轮窄区间估计。

## 2　已实际移植的梅滕斯估计

[上游源码](https://github.com/anthropics/formal-math/blob/main/zeta23/Zeta23/FromPNTPlus/Mertens.lean) 来自 PrimeNumberTheoremAnd 的 Goldmakher 路线。保留作者与修改记录，移除无需使用的 Euler–Maclaurin 公式及阶乘等式，在 Lean 4.36 与当前 Mathlib 上重新编译 [ElementaryMertens](lean/ElementaryMertens.lean)。另附 [Apache 2.0](r20LICENSE.txt) 与[原 NOTICE](r20NOTICE.txt)。本轮没有重建整个 Zeta23 工程。

其核心结论为 $x\ge1$ 时
$$
 \left|\sum_{d\le x}\Lambda(d)/d-\log x\right|\le\log 4+4 .
$$
在本地 [BandMass](lean/BandMass.lean) 中用两端相减和逐项非负性得到，对任意 $1<x\le y$ 以及位于 $(x,y]$ 内的任意素数子集 S，
$$
 \log x\sum_{p\in S}p^{-1}\le \log y-\log x+2(\log4+4).
$$
于是[复合列数证明](r20price.md)最后一步中，取 $x=\max(N^z,N^{.175}/m)$、$y=N^{.175+2\rho}/m$，若 $y<x$ 直接计零。否则这段倒数和至多 $2\rho/z+2(\log4+4)/(z\log N)$，足以替代所引的窄带 Mertens 上界。它对筛选后的任意子集也成立。狭带下界和精确常数的乘积渐近仍需另证。

## 3　哪些部分经过核验

[双端筛法](r20proof.md) 用线性筛与 Mertens 公式，[分组权](r20blue.md) 使用 BV 和模型的正半定估计，[短区间](r20red.md) 分别用 Grimmelt 的素数下权与 Matomäki、Radziwiłł、Tao 的平均相关，[额外增益](r20extra.md) 用 Maynard 定理 1.2。这些解析输入以论文为依据。后者的 Q₂、Q₃ 范围及主项差由 [独立脚本](r20verifycost.py) 作有理数检查，八格部分另用十进制中点积分排查方向错误。只有 [r20cost.py](r20cost.py) 的向外取整用于八格不等式的证明。

Lean 文件的精确依赖由审计日志给出。局部代数已经编译不能替代完整渐近命题的内核检查。两个冻结命题在本轮目录检查时仍开放且不接收部分归约。无上传，无公开分支，无 PR。
