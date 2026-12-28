# 全选以后，删掉哪张面都不够

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [两种权](boundary-weight.md) · [公共边](shared-edge.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

同一张图，同一批顶点，同一批面，同一个存在性问题。我们只改每个局部项记什么，能用的手术就变了。

以下用本项目的完整归约场景。令 $\mathcal F$ 是删中心后保留的全部三角面，$a(T)=(2+t(T))k(T)$。有两个同时成立的结论。

$$
\text{对每个 }F\in\mathcal F,\qquad
a(\mathcal F\setminus\{F\})<a(\mathcal F),\qquad b(\mathcal F)=0.
$$

见 [`every_deletion`](Lean/FourteenTopLayerResult.lean#L81)、[`invisible`](Lean/FourteenTopLayerResult.lean#L91)。面数为奇数，见 [`odd`](Lean/FourteenTopLayerResult.lean#L77)，所以第一式确实在拿一个负项的绝对值与相邻正项相比。

## 为什么每个方向都变轻

1. 选进全部面，内部边全部两两消去，只剩外边界的五环。核条件让隔一位的两点同值，沿五环隔步走能访问每一点。于是核恰好由边界恒同、内部任意的标价组成。十对全都恒同，$a=12k$，而直接读四比一得到零。见 [`constant`](Lean/FourteenTopLayerRim.lean#L78)、[`all_ten`](Lean/FourteenTopLayerAll.lean#L61)。
2. 本归约场景为每条边界对角线提供了一份两端同名的合法实现，所以没有这条弦。这里用到了这些实现可以分别存在的假设。任何一张三角面至少有一个内点。见 [`no_chord`](Lean/FourteenTopLayerInterior.lean#L63)、[`no_three`](Lean/FourteenTopLayerInterior.lean#L91)。
3. 在要删的面上挑一个内点。只亮这一个点的向量属于旧核，切换以后却不属于新核。同时它在三角形上区分了一个点，根据[切换公式](triangle-toggle.md)，新核的大小不会超过旧核。见 [`isolate`](Lean/FourteenTopLayerLost.lean#L78)、[`one_delete`](Lean/FourteenTopLayerLost.lean#L88)。
4. 若新的恒同对数少于十，直接得到 $a'<a$。若还是十，新核的每个向量仍在五处同值，故新核包含在旧核中，刚才那一个向量证明包含是严格的。见 [`contained`](Lean/FourteenTopLayerAll.lean#L108)、[`strict_loss`](Lean/FourteenTopLayerAll.lean#L121)、[`smaller`](Lean/FourteenTopLayerResult.lean#L64)。

## 一张能手算的图

取外五环，在里面添一点，连向这五点，得到五张面。全选以后外五点同值，内点任选，故 $k=4$，$a=48$。删一面，原来被删面上的边界边换成绕内点的两步，剩下六环。核允许沿六环交替放两个任意值，所以 $k'=4$。五处边界分成三处、两处，$t'=3+1=4$，故 $a'=24$。这两项中都没有四比一。

手算只演示核的变化。上面的定理在原归约场景中证明，不要求这张示意图满足归约的全部前提。

## 还留下什么可能

按 $a$ 计权，只准把每个负项交给一个相邻的正项，这个方案在全选处已经行不通。允许几个正项共同分担时，上述比较就没有排除力。直接按 $b$ 计权，全选项根本无需处理。这两条路线下一步都需要看清同一批核向量在五处究竟能取哪些读数。

[补表的精确权重](paired-terms.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
