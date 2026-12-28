# 看每一位都各占一半，会漏掉哪些信息

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [联合计数](phase-mass.md) · [回到图上的路径](root-signal.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

取全部真实实现。每一份都读出一组五位方向 $\rho$，方向 0 给符号 $+1$，方向 1 给 $-1$，写作 $\sigma_i=(-1)^{\rho_i}$。下文始终固定同一张盘、同一组五圈读数和同一列第三点。

**假若无出口，任取奇数个位置，它们的符号乘积在全部实现上的和为零。反过来，只要找到一个非零的奇阶读数，整张盘就有出口。** 见 [`odd`](Lean/FourteenJointSignResult.lean#L64) 和 [`signal`](Lean/FourteenJointSignResult.lean#L72)。按互异位置来选，共有五个一阶、十个三阶和一个五阶检验。

## 一　同时读五位究竟增加了什么

先用一张人为的读数表做对照。让前三位遍历 $000,011,101,110$，后两位各自自由，十六行各记一次。每一个单独位置都恰好一半 0、一半 1。前三位的符号乘积却每行都是 $+1$，总和为 $16$。这张表示范单独计数会漏掉什么，不声称它来自某张平面图。

对真实的无出口假设，按五位分组计数有

$$
\sum_{(p,q)} F(\rho(p,q))=\sum_{\rho} N_{Y,Z}(\rho) F(\rho).
$$

全反 $\rho\mapsto\bar\rho$ 保持右边各组的重量。若 $F(\bar\rho)=-F(\rho)$，两组就精确抵消。奇数个符号的乘积满足这一条件。见 [`expand`](Lean/FourteenJointSignGroup.lean#L81)、[`reflect`](Lean/FourteenJointSignFlip.lean#L52)、[`vanishes`](Lean/FourteenJointSignFlip.lean#L64)、[`turn`](Lean/FourteenJointSignResult.lean#L53)。没有用随机独立假设。

## 二　把自由的那个方向抽出来

任选一席 $i$ 当参照，记录每一席和它相同还是相反，即 $r_j=\rho_j\oplus\rho_i$。同时反转五位不会改变任何 $r_j$。把所有满足任意条件 $P(r)$ 的实现挑出来，在这批实现中，$\rho_i=0$ 和 $\rho_i=1$ 的实现数仍然相等。见 [`fair`](Lean/FourteenJointSignFlip.lean#L72)、[`independent`](Lean/FourteenJointSignFlip.lean#L82)。

所以在非空的均匀样本里，参照位与整份相对关系独立。相对关系自己仍可受到很强的约束。比如[相邻第三点](relative-phase.md)就能把两位锁成相同。对这两位取乘积，反转时两次负号抵消。这个保留下来的偶阶读数能给出[真实根路的数量下界](root-signal.md)。

困难也因此更明确了。我们证明了“非零就有出口”，还没有证明每张需要处理的盘都会给出非零的奇阶读数。这里也没有证明存在出口能反推这十六个检验里必有一个非零。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
