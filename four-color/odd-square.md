# 五个符号的平方，为什么只剩四比一

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [主文](kernel-field.md) · [对角线余量](five-diagonals.md) · [五点实验](kernel.html) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

五个边界点不再报颜色，只报第一位对应的符号 $\sigma_i=(-1)^{p(y_i)}$。设

$$
R(p)=\sum_i \sigma_i,\qquad Q=\sum_p S_p R(p)^2 .
$$

$Q$ 没有除以 $Z$，所以还不知道图是否有解时也能用。$R$ 是奇数。若五个符号都相同，第二位必须沿五环交替，回到起点必定冲突。凡是 $S_p>0$ 的簇，就只剩 $|R|=1$ 或 $3$。见 [`obstruction`](Lean/FourteenFiveMomentBound.lean#L50)、[`square`](Lean/FourteenFiveMomentBound.lean#L80)。

## 一　两种读平方的办法

把同一个平方展开，五个单项平方都是一，十对交叉项恰好分成五条旧边和五个对角位置。

$$
R^2=5+2\sum_i \sigma_i\sigma_{i+1}+2\sum_i \sigma_i\sigma_{i+2}.
$$

每条旧边的加权和是 $-Z/3$，每个对角位置给 $C_i$。记 $M=Z+3\sum_i C_i$，由 [`polar`](Lean/FourteenFiveMomentSpin.lean#L63)、[`edge_terms`](Lean/FourteenFiveMomentAverage.lean#L59)、[`polar_sum`](Lean/FourteenFiveMomentAverage.lean#L82) 得

$$
3Q=3Z+2M.
$$

另一种读法不管次序，只认有多少个正号。记四比一各簇的总权为 $W=\sum_{|R(p)|=3}S_p$。三比二给 $R^2=1$，四比一给 $9$，五比零的权为零。因此 $Q=Z+8W$。两个等式合起来就是

$$
M=12W .
$$

这一系数来自平方读数相差八和三种二分的对称性，和[十二项分量](twelve-defect.md)中数的对边出现次数含义不同。见 [`sum`](Lean/FourteenFiveMomentResult.lean#L50)、[`twelve`](Lean/FourteenFiveMomentResult.lean#L66)。

## 二　把严格性还给原来的问题

所以 $Q>Z$ 就能放回中心。等价地，找一份四比一的边界读数，再把第一位扩张到内部，要求没有一批奇数条边能使每点通向两类的选中边数都为偶数。见 [`second_criterion`](Lean/FourteenFiveMomentResult.lean#L92) 和 [`four_to_one`](Lean/FourteenFiveMomentResult.lean#L72)。

只看**存在**，还有一条简短的解释。若已有能放回中心的四色，五环必用三个名字，出现次数是二、二、一。将两个出现两次的名字放在同一组，把剩下的名字和中心名放在另一组，就得到四比一。反过来，能补全的四比一在环上最多用三个名字。这个观察本身很短。前面的推导额外求出了每簇的权、正负如何抵消，以及五条对角线同时取等时的精确量。

## 三　先用五个点检查

[互动页](kernel.html)用五环加 $02,03$ 两条边。三个三角形都含零号点。取零号点为少数，其余四点同号，第二位沿 $1,2,3,4$ 交替即可。若把少数点换成一号，三角形 $023$ 就全部同号，选这三条边正好给出奇数见证。

此图的 $Z=24$，五个 $C_i$ 依次为 $-8,8,8,-8,0$。故 $M=24$。恰有两份四比一读数有解，它们互为整体换号，各重一，确实有 $12W=24$。这张小图用来解释公式，含有边界弦，不冒充最小反例归约的完整场景。

要继续推进，就要针对真实归约场景排除 $Q=Z$。从“每张图的每份读数都共用同一批点”得到上面这些等式，从平面性得到严格不等式的工作还有待完成。

[保留边界以后的核权重](boundary-weight.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
