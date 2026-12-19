# 从公开工具取到的实际接口

[r14refs.json](r14refs.json) 记录本次对 makai891124-prog 可检索到的 27 个公开仓库的清单、12 个项目 README 的 Git blob、直接编译的源码与许可证、外部项目入口。查询仅含公开仓库名和项目路径。保留 [上一轮迁移表](r13transfer.md) 及此前的 sources.json 供追溯。这里区分代码复用、方法借鉴和外部数学输入。

## 直接参与证明的个人工具

* [das-mathpy-universal-toolkit 的 M03](https://github.com/makai891124-prog/das-mathpy-universal-toolkit/blob/main/lean/M03_FourierBooleanInfo.lean) 完整源码已在本地以 Lean 4.36.0 编译，git hash-object 得 61479e1a0d599df0cdf6589d30a2faeb6e12acd6。MIT 许可另附。直接调用 Walsh 反演与 Parseval，见 [WalshLoad](lean/WalshLoad.lean)。这是确实参与新证明的依赖。
* [星汉计划](https://github.com/makai891124-prog/Xinghan-Project) 中延迟可区分和再读的两种含义，在 [复用分析](r14measure.md) 中化为对角采样与乘积采样的差。[mathpy](https://github.com/makai891124-prog/mathpy) 的 Gram 形式与 [das-distinction-foundations](https://github.com/makai891124-prog/das-distinction-foundations) 的观测相容问题在这里用实平方和直接复证。没有把同构类的语义直接当作算术权重。
* [有限单群项目](https://github.com/makai891124-prog/finite-simple-group-obstruction-forcing) 中区分局部障碍与全局结论的做法用于割与入口。量子纠错的校验位与这里的符号有类比，但不提供素数密度。[Möbius 几何项目](https://github.com/makai891124-prog/das-mobius-forcing-confinement) 的投影变换不同于这里整除格上的算术 Möbius 函数。没有从相似命名推定可移植性。
* [已核验证明仓](https://github.com/makai891124-prog/goldbach-verified-lean4-proofs) 用于核对有限证书分块经验。原有的低阶插值思想在乘积受限时表现为整列缺失，三阶泄漏是这一轮直接可量化的环节。未把官方其他题的结论改写为这两题已获核验的证明。其余个人项目没有逐一构建，未引入机器学习权重、量子模拟或数值拟合的假设。

## Claude 相关开源工程的边界

* 本次重新读取 [Anthropic 官方 formal-math](https://github.com/anthropics/formal-math)，README 列出 zeta23、3sum-apsp、eth、vp-vnp、lattices 与 isp-hilbert-spaces 六项，各有独立工具链。这里借鉴 zeta23 的重数与谱分拆、有限归约的分层审计。没有从单零点比例推出所有 Dirichlet 特征的零点结论，亦未导入无关的项目。
* [lsernau/grh-lean](https://github.com/lsernau/grh-lean) 是另外的研究归档，README 说明来自 Levent Alpöge 与 Claude 的工作，由作者、Anthropic 同事与 Claude 合作缩编。[Lean-Goldbach 封装](https://github.com/alpha-squared-labs/Lean-Goldbach/blob/main/LeanGoldbach/FromGRH.lean) 在 lakefile.toml 锁定 72fead102f663d5c7a407964a13dc0cf9d977207 的 grh 子工程。这里核对了 lowRepresentationCount_bound_69_200_fromGRH 的接口，未移植其全部依赖。
* [goldbach-frontier](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier) 是独立协作项目。按 [声明表](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/main/STATEMENTS.md) 所述的工程复验状态处理。使用 [DoubleSieve](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/main/lean/Goldbach/Unconditional/DoubleSieve.lean) 中低表示数的 83/641 指数，不把零表示数的 29/225 直接移给低表示数。使用 [Core](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/main/lean/Goldbach/Unconditional/Core.lean) 中 1/3 指数的渐近式时单独处理两端、素数幂和截断。未假定这些外部工程已在官方导入许可中，未将其代码混入本地证明。上述估计均按外部输入列示。
* 真正逐中心的短列论证另用 [Maynard 定理 1.2](https://arxiv.org/pdf/2006.08250#page=3) 的嵌套上确界、[Bombieri–Vinogradov](https://ford126.web.illinois.edu/sieve2023.pdf#page=35) 与筛法，参数逐项见 [r9mixed](r9mixed.md) 和 [r14blue](r14blue.md)。共享面推导中的最大公因数和参考 [de la Bretèche 与 Munsch](https://arxiv.org/abs/1812.03788)。上列输入都未作为无前提公理加入本地 Lean。
