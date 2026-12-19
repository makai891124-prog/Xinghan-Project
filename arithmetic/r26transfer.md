# 工具迁移与证据范围

本轮按账户可见清单读取了下列 27 个仓库的说明，逐个保存链接和 Git 对象编号，见[来源记录](r26refs.json)。表中明确“直接复用”的项目进入 Lean 依赖图。其余仅列核对的方向或局限。没有对所有文件做逐行证明审计，也没有调用每个训练、模拟及物理工具。仓库作者对速度、证明数量或物理意义的自述不作为数学假设。

|仓库|与本次问题的接点|
|---|---|
|[H2Q-MicroStream](https://github.com/makai891124-prog/H2Q-MicroStream/blob/main/README.md)|四元数的分量与模平方检验|
|[H2Q-Transformer](https://github.com/makai891124-prog/H2Q-Transformer/blob/main/README.md)|多头处理同一记录的限制|
|[H2Q-Evo](https://github.com/makai891124-prog/H2Q-Evo/blob/main/README.md)|以可重放观测区分训练主张与证明|
|[rlm](https://github.com/makai891124-prog/rlm/blob/main/README.md)|递归调用与重复读取分开计数|
|[das-tensegrity-os](https://github.com/makai891124-prog/das-tensegrity-os/blob/main/README.md)|核对先后读数与因果条件|
|[DAS-AGI](https://github.com/makai891124-prog/DAS-AGI/blob/main/README.md)|核对额外 Clifford 关系属于哪一层|
|[das-self-evolving-orchestrator](https://github.com/makai891124-prog/das-self-evolving-orchestrator/blob/main/README.md)|将搜索、验算及审计分开|
|[das-hypercomplex-matrix-agi](https://github.com/makai891124-prog/das-hypercomplex-matrix-agi/blob/main/README.md)|实标量输入下的超复数读出限制|
|[gr-qc](https://github.com/makai891124-prog/gr-qc/blob/main/README.md)|物理解释须指定实验，未借用物理定理|
|[qwen4-hyperstream](https://github.com/makai891124-prog/qwen4-hyperstream/blob/main/README.md)|并发深度和总费用分开|
|[quat-qec-sim](https://github.com/makai891124-prog/quat-qec-sim/blob/main/README.md)|检查多份读出的独立性条件|
|[das-distinction-foundations](https://github.com/makai891124-prog/das-distinction-foundations/blob/main/README.md)|直接复用三份基础模块，另核对 LLM 矩阵文件|
|[das-mathpy-universal-toolkit](https://github.com/makai891124-prog/das-mathpy-universal-toolkit/blob/main/README.md)|直接复用 M03，另核对 M01 与 M04 接口|
|[das-quantum-advantage](https://github.com/makai891124-prog/das-quantum-advantage/blob/main/README.md)|没有从模拟速度推导算术供给|
|[goldbach-verified-lean4-proofs](https://github.com/makai891124-prog/goldbach-verified-lean4-proofs/blob/main/README.md)|参考正交表与分块核验的组织思路|
|[manhua-agi-roadmap-and-audits](https://github.com/makai891124-prog/manhua-agi-roadmap-and-audits/blob/main/README.md)|沿来源清单回查工具|
|[das-unified-ql-agi](https://github.com/makai891124-prog/das-unified-ql-agi/blob/main/README.md)|区分投影观测与完整内部态|
|[Xinghan-Project](https://github.com/makai891124-prog/Xinghan-Project/blob/main/README.md)|直接复用第一册，核对第九册条件|
|[mathpy](https://github.com/makai891124-prog/mathpy/blob/main/README.md)|核对预印本同版说明|
|[das-mobius-forcing-confinement](https://github.com/makai891124-prog/das-mobius-forcing-confinement/blob/main/README.md)|比较投影识别丢失的信息|
|[finite-simple-group-obstruction-forcing](https://github.com/makai891124-prog/finite-simple-group-obstruction-forcing/blob/main/README.md)|检查局部障碍与全局粘合之别|
|[HyperSSM](https://github.com/makai891124-prog/HyperSSM/blob/main/README.md)|记忆与查询空间分层|
|[das-vital-agi](https://github.com/makai891124-prog/das-vital-agi/blob/main/README.md)|观测更新的先后依赖|
|[das-autoevolve-agi](https://github.com/makai891124-prog/das-autoevolve-agi/blob/main/README.md)|候选生成器和验证器独立|
|[hyperssm-massive-qsim](https://github.com/makai891124-prog/hyperssm-massive-qsim/blob/main/README.md)|只用张量分解计算可证维数|
|[QRLM-CUDA](https://github.com/makai891124-prog/QRLM-CUDA/blob/main/README.md)|区分宽度与可分辨状态数|
|[quat-qft-sim](https://github.com/makai891124-prog/quat-qft-sim/blob/main/README.md)|比较 Walsh 换基与截断|

## 直接复用的路径

1. 星汉第一册 Arithmetic 由 ReuseTensor 导入。DAS 的 DistinctionCore、BinaryPrecision、RepresentationTheory 经 MaskEnergy 导入。后者直接使用任意位数的 Walsh 反演框架与 Parseval 恒等式。原始代码按 Git 对象逐份核验，许可随包。M03 的三位整数变换在 ShiftTensor 中按块迭代，再由 ShiftBridge 送回平行四边形原题量词。
2. 已核验题库有 85,585 项索引快照。SupportMemory 导入 Conjectures.Goldbach.Hpz79sBudget，使用它的组合数、错答数和重复实验的真实前提。此前 Hpi18vPatternDegree 等由历史归约保留。冻结题的 imports 为空，未引入 ResearchSupport，不把本地研究辅助文件当成平台自带模块。两个目标和索引位置见 targets.json、manifest.json。
3. [OpenAI 原稿](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex)与用户的 mathpy 分支同版说明核对后，使用平面定理的误差条件推导[外部定理下的推论](r26atg.md)。只对角张量构造及部分有限恒等式由本轮 Lean 检查。未从外部论文宣称获得新的素数分布定理。
4. [Anthropic 的 formal-math](https://github.com/anthropics/formal-math/blob/main/README.md) 本次读取目录列出六个项目。复核 zeta23 的目标只涉及零点比例，无法给冻结题的逐导子局部 GRH。3sum-apsp 的程序和成本量词提示要把输入、读数、代价与输出分别建模。eth 与 vp-vnp 的计算模型也不直接控制按除数定价的实权线性系统。isp-hilbert-spaces 的不变子空间结论不提供这里的具体有限矩阵界。本轮没有从该仓库引入证明依赖。将搜索候选、固定陈述、内核检查、独立验算分别存档，以便检查从有限数值到无穷量词之间的断点。
5. [平台规程](https://www.goldbach.tech/join-zh.txt)及[官方 CLI](https://github.com/Goldbach-Proofs/goldbach-proofs-cli)要求按冻结目标验收。两项均关闭子题通道。核验通过之前不开放分支、不建 PR，不将任何私人工作记录放进本包。
