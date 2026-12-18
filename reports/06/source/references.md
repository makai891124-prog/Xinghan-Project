# 资料定位与贡献边界

2026 年 12 月 18 日核对。页码按链接中的 PDF 文件页序。原始资料用于说明背景和目标公式。第六份报告的条件与结论应按正文、随附代码的对应声明理解。

## 第 02、03 节的操作语言

Jean-Éric Pin 的 [Syntactic semigroups](https://www.irif.fr/~jep/PDF/HandBook.pdf#page=10) 第 3.2 节介绍双侧语境下的句法同余。这里将可替换性应用于可复用记录。第五份第 02 至 07 节关于有限生成可见交换群及维数判据的 Lean 工程已随本册携带。

第 03 节把等变性限定在一整份数据的换名轨道上。若要求作出选择，还可以引入额外决定规则。只保留商群未必保留原始二元函数。

## 第 05 至 15 节的时间实验

Matthew O. Williams、Ioannis G. Kevrekidis 和 Clarence W. Rowley 的 [A Data-Driven Approximation of the Koopman Operator: Extending Dynamic Mode Decomposition](https://arxiv.org/pdf/1408.4408#page=21) 第 5.1 节说明随机动力系统的一步观测演化可表示为条件期望。本文只取坐标函数并检验是否精确封闭。没有把拟合出的近似回归矩阵直接当作真实的逐状态条件响应。

第 09 至 15 节的矩阵公式、有限转移表、反例及阈值均在正文中另行推导。复算使用 source/experiments.py，未调用外部数据。第 26 节使用条件独立和乘子估计，从第 17 节推出二态马尔可夫模型的结论。

## 第 16 至 24 节的角度与格点极限

- Terence Tao 的 [Higher Order Fourier Analysis](https://terrytao.wordpress.com/wp-content/uploads/2011/03/higher-book.pdf#page=14) 命题 1.1.2 给出经典 Weyl 等分布判据。本报告处理一列不同的带权概率表，只要求无向角度的均匀化。
- [Mathlib 圆周傅里叶分析](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Fourier/AddCircle.html) 中的字符、三角多项式稠密性用于 EvenMix.lean。在线文档会变动，实际编译依赖由 lake-manifest.json 锁定。
- 第五份《从一个比特到两个方向》第 18 至 23 节的纸面论证是直接起点。第六份 HistoryLimit.lean 同时给出保留平均伸长条件的 history_limit 和去掉该独立条件的 history_exact。后者依赖非零乘子在有界范围内取值有限及长度存在正下界。

## 第 27 节的算术张量目标

OpenAI 的 [Arithmetic tensor geometry 公开 TeX](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L164-L177) 第 164 至 177 行列出共享索引乘积、凸包半周长及以 2 为底的对数价格。若主分支行号变化，可搜索 “For independent indices”。本文只核对在同一方格中有限组共享索引的目标价格。这里没有证明原文中的算术逼近下界或一般张量限制定理。

以上材料不构成实验室测量，也不据此主张文中方法具有优先权。
