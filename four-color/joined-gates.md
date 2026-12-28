# 两种投影都能取到一半吗

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [一半的上界](half-bound.md) · [最早的五位投影](five-phases.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

把[入端和出端](two-gates.md)放到同一幅图上。一份实现 $f$ 是连接 $L(f)$ 和 $R(f)$ 的一条边。现在固定其中一条边，记

$$
U=\{g:L(g)=L(f)\},\qquad V=\{g:R(g)=R(f)\}.
$$

写 $\ell=|U|,\ r=|V|$，把 $f$ 本身也算进去。两边的交恰有一份实现，因此

$$
|U\cup V|=\ell+r-1.
$$

见 [`unique`](Lean/FourteenCrossGateWeight.lean#L62)、[`union`](Lean/FourteenCrossGateWeight.lean#L81)、[`weight`](Lean/FourteenCrossGateWeight.lean#L93)。这是这一轮使用容斥的地方。交叠量由同一张图的联合读数确定。

## 在切口换第一帧

从 $s$ 走十步到 $t$。如果本层另有一份真实实现 $u$ 满足

$$
R(u)=R(s),\qquad L(u)=L(t),
$$

把第一帧换成 $u$，第一步照旧接得上，最后又能接回来。这就违反了十时刻整数环绕。见 [`start`](Lean/FourteenCrossGateSwap.lean#L55)、[`ban`](Lean/FourteenCrossGateSwap.lean#L70)、[`sep`](Lean/FourteenCrossGateSwap.lean#L75)。

因此，只要两批实现 $S,T$ 有这样的性质，任取 $s\in S,t\in T$ 都能找到上述的 $u$，就有 $|S|+|T|\le N$。理由是 $F_{10}(S)$ 根本不能进入 $T$，而十步传输保持计数。见 [`capacity`](Lean/FourteenCrossGateJoin.lean#L56)。$u$ 可以随这对端点而改变，甚至可以不在 $S,T$ 中。若 $S=T$，得到[半数上界](half-bound.md)的推广，见 [`complete`](Lean/FourteenCrossGateJoin.lean#L74)。

|起点批次 $S$|终点批次 $T$|用哪份实现接合|
|---|---|---|
|$U\cup V$|$U$|若 $s\in U$，取 $s$。否则取 $f$|
|$V$|$U\cup V$|若 $t\in V$，取 $t$。否则取 $f$|

两行分别由 [`into`](Lean/FourteenCrossGateJoin.lean#L97)、[`out`](Lean/FourteenCrossGateJoin.lean#L104) 实现。代入并集大小，得到 [`joint`](Lean/FourteenCrossGateResult.lean#L51) 的结论

$$
\boxed{2\ell+r\le N+1,\qquad \ell+2r\le N+1.}
$$

## 用小数看等号

若 $N=4$，$\ell=2$ 逼出 $r=1$。若 $\ell,r$ 都至少为二，则整组至少有五份。这里只给必要条件，还没有构造出五份就能取等的圆盘。

沿时间前进时，$r$ 又是下一帧的入端实现数。也就是说，某一层入端恰占一半，沿轨迹的前一个、后一个入端就都只能各占一份。见 [`adjacent`](Lean/FourteenGateTravelResult.lean#L64)、[`before`](Lean/FourteenGateTravelResult.lean#L87)、[`neighbor`](Lean/FourteenGateTravelResult.lean#L76)。这个局部结论还会扩展到[整个十步周期](time-splice.md)。

[读数单一在平面上意味着什么](small-mass.md)

[把一整批分支的容量都算上](branch-total.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
