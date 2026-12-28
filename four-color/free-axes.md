# 一个投影究竟丢掉几位

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [交界读数](two-gates.md) · [读数唯一与森林](small-mass.md) · [十六格互动表](contact-grid.html) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

设一张去心圆盘的外圈、第三点、五位组和时间层已经固定。取一份真实实现 $f$。我们把每个点的位置记住，暂时只接收

$$
L(f)=(D_f,B_f).
$$

上次问，什么时候可以把整份实现恢复？现在问，恢复时**最少还要补充多少个二值问题的答案**？

画出 $AC$ 诱导子图。把接到外圈的分量拿开，如果还剩 $m$ 个分量，恰好有 $2^m$ 份同组实现给出原先的 $L(f)$。换成 $R(f)=(B_f,C_f)$，指数就换成不接外圈的 $AD$ 分量数。见 [`left_exact`](Lean/FourteenFieldWidthResult.lean#L73)、[`right_exact`](Lean/FourteenFieldWidthResult.lean#L78)。两式都无需整盘无出口的假设。

## 上界来自辨认

从余下每个分量挑一个代表点。问它是否读作 $A$。分量的划分可以在看完第一份实现之后固定下来，因为另一个给出同样 $L$ 的实现保留了全部 $AC$ 顶点和连接关系。见 [`exists_basis`](Lean/FourteenFreeAxesBasis.lean#L111)、[`same`](Lean/FourteenFreeAxesRead.lean#L57)、[`transfer`](Lean/FourteenFreeAxesRead.lean#L72)。

相邻的两点必须一个读作 $A$、一个读作 $C$。分量里一处定向，沿路就全部定向。接触外圈的那些分量已经有了方向。代表点全都同读的两份实现于是处处相同，见 [`coordinates`](Lean/FourteenFreeAxesRead.lean#L81) 与 [`read`](Lean/FourteenFieldWidthCell.lean#L91)。所以至多有 $2^m$ 份。

## 下界来自操作

不同的代表点属于不同分量。任选一个，把它所在的整个分量交换两色。[第三点的限制](six-paths.md)保证这不会改变五位读数，也不改变外圈。其余代表点不受影响。新得到的仍是同一批实现，所以第二次、第三次仍能这样做。见 [`set`](Lean/FourteenFieldWidthCell.lean#L67)、[`axes`](Lean/FourteenFieldWidthCell.lean#L86)。

把任意一位固定为是或否，剩余各位仍可单独翻动。两边各有见证，按剩余位数归纳得到至少 $2^m$。只找到了部分互异分量也有下界，见 [`left_min`](Lean/FourteenFieldWidthResult.lean#L83)、[`right_min`](Lean/FourteenFieldWidthResult.lean#L89)。

这两半论证可以分别搬走。**独立翻动**给出 [`bound`](Lean/FourteenBinaryWidthLower.lean#L87)，**读数足以辨认**给出 [`limit`](Lean/FourteenBinaryWidthResult.lean#L67)。两者共同成立才得到 [`exact_width`](Lean/FourteenBinaryWidthResult.lean#L88)。在这样的非空有限集合上，少于 $m$ 个二值回答至多区分 $2^{m-1}$ 份（$m>0$），所以代表点的办法正好达到所需位数。

[带上十步回返再看指数](power-at-gate.md) · [两批方向能否同用](mixed-axes.md)

[标架的双控制](dual-control.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
