# 全体图像怎样限制同一时刻的旋转

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [双控制索引](origin-notes.md) · [整块区域](whole-quadrant.md) · [受阻方向](direction-cone.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

一块图形独立读时，有界就能让它在任一方向保留自己的象限。一批图形同时读时，可以让这批图形共同给出原点能去的位置。即使原点允许跳到图外，这个位置也未必存在。

## 怎样保留一个点在图中的身份

把本次要看的点列出来，每个点带着所归属区域的标签 $f(p)$。同一位置若同时属于两个闭区域，在表中为这两种归属分别留一条记录。对有限多边形，检验每块的所有顶点就够了，因为闭象限是两个闭半平面的交。Lean 直接处理有限记录表和规定的投影。

选好转角，记第一坐标投影为 $\pi$。每条记录的第一位要求它在阈值的正侧或负侧。给任意一对负侧记录 $p$ 和正侧记录 $q$，都必须有

$$
\pi(p)\le\pi(q).
$$

两组都非空时，可选阈值正好在负侧最大值和正侧最小值之间。若其中一组为空，只剩单边约束。两组都空时任意。见 [`before`](Lean/FourteenCommonFrameAxis.lean#L32)、[`iff_exists`](Lean/FourteenCommonFrameAxis.lean#L77)。

不仅能判断，还能逐条处理记录。从一个默认阈值开始。新点若已经满足要求，保留原值。否则只把阈值移到新点的投影值。两两次序条件正好保证原来已经通过的记录仍全部通过。见 [`appends`](Lean/FourteenCommonFrameAxis.lean#L41)、[`holds`](Lean/FourteenCommonFrameAxis.lean#L47)、[`build`](Lean/FourteenCommonFrameAxis.lean#L62)。

## 两根轴和任意多个时刻

第二根轴也做一次同样的事。正交基把这两个阈值还原为同一个原点。见 [`required`](Lean/FourteenCommonFrameResult.lean#L32)、[`choose`](Lean/FourteenCommonFrameResult.lean#L38)。每个时刻允许换一批记录、换方向，标签始终跟着自己的归属。只要每批的两项次序条件同时满足，就能逐时刻得到标架序列。反过来也成立，见 [`timing`](Lean/FourteenCommonFrameResult.lean#L42)。

减少这一刻参与的记录，只会放宽角度的限制。交换记录的先后，许可的转角集不变。见 [`restrict`](Lean/FourteenCommonFrameResult.lean#L52)、[`exchange`](Lean/FourteenCommonFrameResult.lean#L56)。

## 转动半圈能看到什么

同一批记录保留同样的标签。若转动前与转动半圈后都可行，哪怕允许换原点，任一坐标上要求相反符号的两条记录在那根轴的投影必须相等。两个方向给出的不等式刚好相反，见 [`force`](Lean/FourteenCommonFrameResult.lean#L60)。

这与[两次联合观测](joint-hit.md)里的半圈转动用途不同。那里用两次共同命中缩小候选点集。这里要求全批记录在两次都服从相同标签。要问是否连一个可用转角也没有，可以把上述次序条件写成[方向向量的齐次不等式](direction-cone.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
