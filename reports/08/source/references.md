# 阅读来源与论证范围

## 系列内部

第七份《为什么转两次会反向》是本册的直接起点。第 3、7–8 节引出换轴与最小补偿，第 24 节提示时间信息的损失，第 29–31 节给出一般格费用极限问题，第 32 节引出选择机制。本册的第 2–11、12–26、27–36、37–39 节分别展开这些问题。所需前册 Lean 证明包含在本包中。

## 外部对照

- [OpenAI, Arithmetic tensor geometry，原文中共享指标的费用定义](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L164-L177)。对照对象是辅助欧氏平面上的凸包半周长。本册第 28 节说明在指定格与历史假设下如何产生同形的费用泛函。这里不从组合公理推出该文的数论定理，也不将其辅助平面解释成已测得的物理空间。
- [Claude E. Shannon, The Zero Error Capacity of a Noisy Channel](https://homepages.cwi.nl/~schaffne/courses/infcom/2014/Shannon_zeroerror.pdf)。第 7、23 节区分严格保证与允许小概率失败。补偿任务按最少库存或标签计数，所用定义与通信信道容量不同。
- [David Wei 等, Observation of brane parity order in programmable optical lattices](https://arxiv.org/abs/2301.11869)。第 38 节用它说明比较不同晶格几何的实验背景。该工作没有检验本文的库存、标签或时间选择假说。

形式证明的具体假设以 Lean 声明为准。外部文献仅作为概念与实验背景，未用作文献优先权或物理必然性的依据。
