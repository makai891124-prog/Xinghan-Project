# 一整簇换向后，碰到的三角形抄到了谁的读数

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [五处至少三处](weak-sides.md) · [长奇环](weak-gap.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

## 一　先把“同”和“异”当作一份独立的报告

给定同一个图上的两份二值报告 $p,q$，每个三角形在每份报告中都含两种读数。写

$$
r(x)=p(x)\oplus q(x).
$$

取一个起点 $u$，设 $r(u)=\varepsilon$。经由 $r$ 值始终为 $\varepsilon$ 的路径，从 $u$ 所能到达的全部点记作 $C$。孤立的起点也在内。允许路径合并、分岔、绕回。选择 $C$ 只需要图和 $r$。

在 $C$ 中把 $p$ 翻转，别处保留，记为 $p'$。那么在 $C$ **连同与它相邻的所有点**上都有

$$
p'(z)=q(z)\oplus(1-\varepsilon).
$$

理由很短。在里面有 $p=q\oplus\varepsilon$，翻一次正好。在外面紧邻的一圈，若 $r$ 仍为 $\varepsilon$，就能多走一步把这点收入 $C$。故这一圈的 $r$ 都等于 $1-\varepsilon$，原值正好。见 [`extend`](Lean/FourteenAgreeSwitchLocal.lean#L119)、[`different`](Lean/FourteenAgreeSwitchLocal.lean#L126)、[`copy`](Lean/FourteenAgreeSwitchLocal.lean#L129)。

## 二　为什么不需要列举局部形状

一个三角形要么完全没有碰到 $C$，要么三个顶点都在上面的范围里。前者照旧，后者三处一齐读到 $q$，或一齐读到 $q$ 的反向。两种读法都出现零和一。由此得到 [`change`](Lean/FourteenAgreeSwitchResult.lean#L100)。整个论证没有使用平面性。

这里“全部”很重要。随便挑一小段路翻，停下来的点外面可能还有另一个相邻的同类点，公式就丢了。

把两份报告的角色对调，得到 $q'$ 也合格，见 [`together`](Lean/FourteenAgreeSwitchResult.lean#L122)。同步翻时，多得了一件事

$$
p'\oplus q'=p\oplus q.
$$

所以只凭新报告和同一起点，就能找回同一簇，再翻一次还原两份报告。见 [`after`](Lean/FourteenAgreeSwitchResult.lean#L127)、[`stable`](Lean/FourteenAgreeSwitchResult.lean#L135)、[`twice`](Lean/FourteenAgreeSwitchResult.lean#L118)。未来要数有多少种不同实现，可以利用这个可逆性来防止不同来源被挤进同一个结果。

## 三　平面性究竟用在何处

在[五处的应用](weak-sides.md)里，仅在排除两条路径同时存在时用到平面分离。一个点的 $r$ 只能取一个值。故连接 $0,3$ 的相异路径和连接 $4,1$ 的相同路径若都存在，必定不相交。这与交错的端点矛盾，见 [`cannot`](Lean/FourteenWeakBoundaryPaths.lean#L108)。

也要看清这个证明用到的另一件小事。三角形的一个顶点与其余两个都邻接。换成长环，一点落在 $C$ 里，远处几格就未必处在同一份抄录范围。要把这一招用到一整圈上，需要新理由。

[逐表守恒](two-reports.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
