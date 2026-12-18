# 第七份报告的参照资料

## 研究起点

第六份报告《时间怎样选出一把尺》中的第 3、6–8、13–15、25–27 节提出问题并在第 26 节给出对称链的纸面证明。第 17–23 节的任意相关历史定理是本册使用的桥梁。主工程已包含所需的前册 Lean 模块，无需另装前册工程。

## 外部资料的具体用途

1. [OpenAI, Arithmetic tensor geometry，原始 TeX 第 164–177 行](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L164-L177) 给出共享指标的凸包半周长赋值。第 35 节只比较成本函数和假设，不把本册结论当成该论文的结论。
2. [Observation of brane parity order in programmable optical lattices](https://arxiv.org/abs/2301.11869) 与[论文正文](https://arxiv.org/pdf/2301.11869) 说明同一实验装置可实现方格、三角格等不同结构。第 32 节以此说明实验背景，未将其用作最小补偿原理的实验依据。
3. [国际晶体学联合会第 22 号教学册](https://www.iucr.org/__data/assets/pdf_file/0019/15823/22.pdf#page=36) 可对照晶体的旋转周期限制。本报告第 11 节只需整数迹和二维特征多项式。
4. [Mathlib 商模基数](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/FreeModule/Finite/CardQuotient.html) 可对照第 05 节和 Counting.lean。证明实际使用的是 [固定提交的源代码](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/FreeModule/Finite/CardQuotient.lean)。
5. [T. Tao, Higher Order Fourier Analysis](https://terrytao.wordpress.com/wp-content/uploads/2011/03/higher-book.pdf#page=14) 用于圆周傅里叶与等分布方法的背景阅读。主工程中的角向收敛和费用连接有独立的 Lean 证明。

本报告没有做穷尽性文献优先权调查。这里的“新增”只相对于前六份报告和其 Lean 模块。
