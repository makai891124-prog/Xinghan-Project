# 不完整的十时刻记录，仍然留下两个单位的有向差

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [严格多数](strict-majority.md) · [内点的颜色](inner-choice.md) · [手算实例](split-example.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

[多数记号](strict-majority.md)可能在一条边上失去覆盖，甚至某个顶点十层都没有记号。仍可把旧的整数边权放到每条边上。这样能比“至少有一处失败”再多保留一项信息。

沿用[模五高度和长对修正](ten-lift.md)。非空的多数记号集至多有三个元素，取时刻之和除以个数的模五值为高度，空集按现有公式取 0。对有向边 $x\to y$，把高度差取到 $[-2,2]$。当两端均为间距四与六的两点集时，把 $+2$ 改成 $-3$，把 $-2$ 改成 $+3$。反向时边权反号。

## 一　逐面看

三条边权的和 $W(f)$ 模五等于三项高度差之和，故为零模五。每条边权介于 $-3$ 和 $3$，所以

$$
W(f)\in\{-5,0,5\}.
$$

这里没有要求每一对时刻集都满足覆盖条件。见 [`increments`](Lean/FourteenPulseFieldBalance.lean#L38) 与 [`charge`](Lean/FourteenPulseFieldBalance.lean#L46)。若面上三条边都保持覆盖，旧的[三角面平坦引理](Lean/TenLift.lean#L46)可以直接用，得到 $W(f)=0$。故每一张非零面都带着至少一条[失去覆盖的边](strict-majority.md)，见 [`locate`](Lean/FourteenPulseFieldLocate.lean#L76)。

## 二　整盘看

外圈 D 记号仍然是原来的五组对径时刻。按物理位置次序依次为 $\{2,7\},\{4,9\},\{1,6\},\{3,8\},\{0,5\}$。外圈每条边权都是 $+2$，所有内边成对消去。所以

$$
\sum_f W(f)=10,\qquad \#\{W=5\}-\#\{W=-5\}=2 .
$$

抽象计数表的证明见 [`integral`](Lean/FourteenPulseFieldBalance.lean#L66)、[`two`](Lean/FourteenPulseFieldBalance.lean#L83)。在真实五位组上见 [`imbalance`](Lean/FourteenTenSlicesResult.lean#L58)。

我们数的是面表中的出现次数。两张正五面可能由同一条边或同一个内点承担。更换空集的标定还可能移动非零面，只有总差固定。不能直接从这个 2 读出两条不相交的路径。可以在[互动图](ten-grids.html)中移动起读帧，观察哪些正负面跟着变。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
