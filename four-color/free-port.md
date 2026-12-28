# 一位能否单独翻动，恰好由一条路径决定

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [五个观察点](five-phases.md) · [空间限制](relative-phase.md) · [计数后还能留下什么](root-signal.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

在[五位标定](five-phases.md)中取真实实现 $p,q$，固定 $q$ 及整条外圈的读数。只允许更换 $p$。下面两件事等价。

* 有另一个合法实现 $p',q$，其外沿五位恰好只在第 4 席不同。
* $Z_4$ 在 $q=1$ 中所在的连通分量没有通到 $Y_1$ 或 $Y_3$ 的路径。

这是 [`exact_toggle`](Lean/FourteenRimShellFixed.lean#L67) 与 [`endpoint`](Lean/FourteenRimShellFixed.lean#L75)。这两句的等价不需要平面性，也不需要假设整张图无出口。这里“只在一席不同”限定五位观测量，内部可能有很多点随之改变。

## 一　固定报告以后，哪些信息还能变

从 $Z_4$ 出发沿 $q=1$ 的边走。由于边的两端不能同时在两份报告中相同，第一份报告 $p$ 沿路必定交替。两份候选 $p,p'$ 在路的一端相同，就在另一端相同。到达外圈后，由于整条边界事先固定，返回来读也只可能有一种答案。见 [`fixed`](Lean/FourteenRimShellFixed.lean#L52)。

若分量不碰边界，就在整个分量上反转 $p$。分量内每条边都一起改变，跨出去的边已经被 $q$ 区分。新报告保持合法。$Z_0,Z_1$ 的两位互反，$Z_3$ 的两位相同，$Z_2$ 的方向只读 $q$。固定 $q$ 就锁住了这四位。$Z_4$ 恰好在被反转的分量中，所以它变了。见 [`rewire`](Lean/FourteenRimShellToggle.lean#L59)。

## 二　换一个起读位置时，它决定了什么

现在从 $p,q$ 接到 $q,r$。若整盘无出口，至少存在一种交接使五位全按预定规律走。**每一种**允许的交接都按这个规律走，当且仅当 $Z_4$ 在 $q=1$ 中接回了外圈，见 [`iff_rooted`](Lean/FourteenRimPhaseControl.lean#L71)。因而对这个点，空间可达性和时间交接的唯一性指向同一个问题。

还有一种常用的逆推法。若另四位给定时，第五位的另一种读数在整张图上都不可能，那么这份 $q$ 中有根路，见 [`pin`](Lean/FourteenRimShellToggle.lean#L87)。这个说法不能随意倒转。更换了 $q$，就可能换掉所问的路径。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
