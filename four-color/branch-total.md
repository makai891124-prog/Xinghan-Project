# 先换一批以后，重新数另一批

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [固定一端](free-axes.md) · [何时能补一格](contact-test.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

在交界处固定 $L(f)$，一共得到 $\ell$ 份实现，记这个集合为 $U$。对每个 $g\in U$，到 **$g$ 自己的双色图** 上重新数自由 $AD$ 分量，记作 $k(g)$。允许在这一步发生原来没有的合并或分裂。

从这个 $g$ 出发，所有同出端的实现共有 $2^{k(g)}$ 份。不同的 $g$ 给出的两批不会有交点。若有交点，这两份 $g$ 就有相同出端。它们本来就有相同入端，因而是同一份。见 [`package`](Lean/FourteenGateSumSum.lean#L102) 与 [`exact_sum`](Lean/FourteenGateSumReach.lean#L74)。所以并集的大小精确等于

$$
\sum_{g\in U}2^{k(g)}.
$$

这里没有把两个独立的平均数相乘。对两个方向分别交换求和次序，见 [`from_left`](Lean/FourteenGateSumReach.lean#L100)、[`from_right`](Lean/FourteenGateSumReach.lean#L109)。

## 整组还要容下什么

现在再加上整盘无出口的假设。并集里任取 $s$，就有 $g\in U$ 与之共用出端。而 $g$ 跟 $U$ 里的任一终点都共用入端。可以在时间交界处用 $g$ 拼接。于是并集的十步像一定避开 $U$。这两批在起始层可以重叠，计算下式依据的是**传送之后的分离**。

$$
\boxed{\ell + \sum_{g\in U}2^{k(g)}\le N .}
$$

见 [`left_total`](Lean/FourteenGateSumResult.lean#L69) 和反向的 [`right_total`](Lean/FourteenGateSumResult.lean#L81)。如果每一个分支至少有 $b$ 份同出端实现，则 $(1+b)\ell\le N$，见 [`uniform`](Lean/FourteenGateSumResult.lean#L93)。例如 $\ell=4$，分支权重分别为 $1,2,2,4$ 时就要 $N\ge13$。数字用来读公式，不主张存在对应的无出口圆盘。

取 $f$ 自己的那一项，其余每项只取一，就得到旧的 $2\ell+r\le N+1$。新式子保留了其余分支的全部余量。

[同一张图上为何出现 9、17、22、48 四个数](contact-example.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
