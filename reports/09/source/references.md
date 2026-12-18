# 研究材料及用途

第八份《先知道哪一支，会改变几何吗？》第 16–17 节的三拍预测问题在本册第 06–11 节重新计算。第 18–23 节的多步整数像、分组和正容限问题对应本册第 18–26 节。第 24–26 节的风险指标对应本册第 27–30 节。第 37–39 节的记忆、预测和复位问题贯穿本册。前册证明已随 Lean 工程提供。

## 对照来源

- [Stanford CS103, Notes on the Myhill-Nerode Theorem](https://theory.stanford.edu/~trevisan/cs103-14/lecture15.pdf)。比较“追加同样的未来能否分开两段历史”的证明方式。这里还需处理平局多解、格点代表和同时恢复的要求。
- [Cosma Rohilla Shalizi 与 James P. Crutchfield, Computational Mechanics: Pattern and Prediction, Structure and Simplicity](https://arxiv.org/abs/cond-mat/9907176)。用于区分预测状态与只完成特定动作的状态。报告六态下界以三拍窗口的最优动作作为任务。
- [Charles H. Bennett, Logical Reversibility of Computation](https://www.cs.princeton.edu/courses/archive/fall04/cos576/papers/bennett73.html)。对照逻辑可逆、保存历史与倒算。报告没有测量物理耗散或推出温度关系。
- [OpenAI, Arithmetic tensor geometry 中的共享费用定义](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L164-L177)。只对照欧氏辅助平面上的半周长形式。闭环证明沿用前册的一般格标定定理，需要两支可同时写为保格复乘法。报告不由形式方向导出算术几何中的数论定理。

外部文献说明问题背景。本文的统计假设、取样口径和控制器接口以正文及 Lean 源码为准。
