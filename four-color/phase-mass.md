# 五位同时反转，有多少份实现跟着走

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [五位标定](five-phases.md) · [奇阶读数](odd-signs.md) · [连接的数量](root-signal.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

固定删心图的有限支撑 $l$，以及五圈 $Y$ 与五个第三点 $Z$。把支撑外的报告位统一补零。对每一个五位向量 $\rho$，记 $N_{Y,Z}(\rho)$ 为五圈读数固定、五位恰为 $\rho$ 的合法报告对 $(p,q)$ 的总数。这里每一对都逐点指定了整图的颜色。

无出口时有一组逐项相等的整数，见 [`equal`](Lean/FourteenPhaseMassResult.lean#L93)。

$$
N_{Y,Z}(\rho)=N_{Y,Z}(\bar\rho),\qquad \bar\rho_i=1-\rho_i .
$$

例如 $00101$ 背后有多少份实现，$11010$ 背后就有多少份。两边同时为零也允许。这个结论对任意支撑都成立，只须支撑无重且包含所有边的端点。

## 一　为什么漏不掉实现的重数

只知道每次可以往前走一步，两份起点有可能走到同一个终点。为避免重数混在一起，先固定中间报告 $q$，把下一份报告的选择规则具体写出来。

令 $U$ 为 $q=0$ 中从 $Y_2$ 出发的分量，令 $m_q$ 在 $l$ 内且在 $U$ 外取 1，其他地方取 0。映射 $p\mapsto p\oplus m_q$ 做两次就是原来的 $p$，还保持支撑。见 [`twice`](Lean/FourteenPhaseMassMove.lean#L47)、[`inside`](Lean/FourteenPhaseMassMove.lean#L50)。对一份合法起点，这条规则给出合法下一步，并让五位按 $T\rho(i)=1-\rho(i+2)$ 走，见 [`same`](Lean/FourteenPhaseMassMove.lean#L59)。

把 $Y,Z$ 同时转两席记为 $RY,RZ$。于是从每一份 $(p,q)$ 都能得到 $(q,p\oplus m_q)$，从后者又能唯一找回前者。即使只证明像落在下一组中，已足够得到 [`forward`](Lean/FourteenPhaseMassResult.lean#L61)。

$$
N_{Y,Z}(\rho)\le N_{RY,RZ}(T\rho).
$$

## 二　一圈给不等式，两圈给等式

上式连续用五次，起读位置复原，五位全反，得到 [`half`](Lean/FourteenPhaseMassResult.lean#L75)。从全反的一组再用五次，回到原计数。沿途是不减的一串整数，首尾相等，因此每一步实际都相等。

这里保留下来的同一性有两个层次。固定 $q$ 时，往返使用同一个分量。沿五圈移动时，每一步都在同一张图上统计全部起点。十步后回到同一组，组内的具体实现可能已经换位。

用这组等式再作[有符号的联合观测](odd-signs.md)，就能分离整体朝向和内部相对方向。

[把联合计数沿时间逐点展开](ten-grids.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
