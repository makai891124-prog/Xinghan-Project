# 资源迁移与验证边界

同日的 sources.json 存 26 个个人公开仓库的筛查记录与 Anthropic 的 11 个文件标识。本轮加入 r13refs.json，存 OpenAI 的 3 份正式范围说明、3 篇预印本的 Git blob 标识，以及两个社区封装文件的本地 origin/main 与 SHA-256。没有把尚未复编的外部材料当成本轮 Lean 结论。

## 个人资料

* [星汉计划](https://github.com/makai891124-prog/Xinghan-Project) 的“同一历史在新观测后才分开”对应全否路径。两条行能被一个素数分开，整个标签却要解决一个最小顶点覆盖。保存每步信息与只保留最终奇偶位的状态数不同，见 r13price.md。
* [das-distinction-foundations](https://github.com/makai891124-prog/das-distinction-foundations) 的低阶可见量用于区分标签等价与可计算费用。这里明示观察者知道 N，没有行号与补数。
* [finite-simple-group-obstruction-forcing](https://github.com/makai891124-prog/finite-simple-group-obstruction-forcing) 启发将局部支集、全图的割与下降闭包分开。窗口分块在整除偏序上作 Möbius 反演，大列的系数估计只用其上方的支集，详见 r13shell.md。
* [mathpy](https://github.com/makai891124-prog/mathpy) 及 [das-mathpy-universal-toolkit](https://github.com/makai891124-prog/das-mathpy-universal-toolkit) 用作精确整除和参数检查的对照。新增 r13query.py、r13blue.py、r13red.py 均独立编写，使用 Python 标准库。没有逐库运行或强行并入不相关模块。

## 形式化与筛法

[Anthropic formal-math](https://github.com/anthropics/formal-math) 的 [zeta23](https://github.com/anthropics/formal-math/tree/main/zeta23) 把零点重数、秩及迹估计拆成独立检查。[3sum-apsp](https://github.com/anthropics/formal-math/tree/main/3sum-apsp) 的有限归约提醒核对输入大小和最坏量词。这一轮分别把同一行在父、子筛中重复出现的次数和全否路径的逐行误差显式计入。属于方法借鉴。没有将 ζ 零点比例移植成逐导子结论，也未导入 Claude 工程。参考 [Anthropic 的说明](https://www.anthropic.com/research/riemann-zeta)。

[OpenAI 003](https://github.com/openai/math/blob/main/lean/docs/003.md) 的外部范围说明覆盖 ζ 和所有 Dirichlet L 的 7/8 半平面。[384](https://github.com/openai/math/blob/main/lean/docs/384.md) 的说明包括所有本原 Dirichlet 特征的临界线结论。r13red.md 及其后两篇把这些分别列为额外输入。两个社区封装与索引快照逐字节摘要相符，前者引用后者所依赖的外部 Main 工程。索引命中不等于本地重建整个工程，也不把仅有的 localGRH 自动扩大到其他导子。即便允许使用全导子输入，例外集仍可能含无穷多合格中心。

[OpenAI 382](https://github.com/openai/math/blob/main/lean/docs/382.md) 区分了论文与比较器核对的声明。其范围说明明确排除了论文的一般张量界。这里用观察矩阵取商得到的内积只是具体统计模型的标定。它和算术张量几何中的范数、张量积估计之间还缺保持操作和范数的映射。

另核对[加权伸缩图](https://github.com/openai/math/blob/main/preprints/Weighted-Dilation-Graphs-Smooth-Shifted-Primes-and-Totient-Fibers-September-24-2026/paper.pdf)、[素数前驱的 Poisson–Dirichlet 分布](https://github.com/openai/math/blob/main/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026/paper.pdf)、[带偶数枚素因子的素数前驱](https://github.com/openai/math/blob/main/preprints/Prime-Predecessors-with-an-Even-Number-of-Prime-Factors-September-17-2026/paper.pdf)。尤其最后一篇第 6.1 定理采用固定线性式 2u+1 的双线性分解，不能直接将其余项当成变量中心 N−p 的一致估计。迁移的做法是先固定指定因子，再合并余下模数的带符号系数，见 r13blue.md 第六节，证明另行给出。

## 新增机器结论如何阅读

* AdjacentBand 与 FourthBand 检查的是 r13red.md 第七节的离散带。Lean 为避免端点特判，采用稍宽的 (2ℓ+1)b 相邻和界，要求 m≥2。由显式误差式仍得同阶 m⁻³ 下界。实际轴抽样、频数和素数供给依然是纸笔前提。
* Grid967 的四段整数余量用内核规约。r13blue.py 还按每对网格直接重算一次。未将有理比较至筛积分的全部分析机检。
* StablePrice、ShellGram、ProbeBound、CoupledCost、Upgrade 与 ParityTree 处理形式化后的计价、矩阵、决策树。具体数据和素数渐近不在这些定理中。
* PowerFlight、BridgePort、DockPort 处理真图的有限归约，保留素数矩形与传播等条件。详见 r13hard.md。
