# 两边加在一起，究竟能独立读几位

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [两侧交叉检验](paired-terms.md) · [按簇计重](whole-cluster.md) · [互动](paired-rim.html) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

仍以 $T,U$ 表示互补两批面。每侧的边界簇数减一记作 $d_T,d_U$。它数的是扣除共同反号以后的相对位数。两侧可以分别选报告，但同一张盘强迫它们满足 $\Omega=0$。

**两侧相对位数之和只能是零、二或四。恰在合计为四时，一侧的报告能否实现，可以只靠对侧全部已允许报告的交叉检验来判断。** 见 [`exact`](Lean/FourteenRimSpaceResult.lean#L90)、[`even`](Lean/FourteenRimParityResult.lean#L104)。

## 一　用同一张表数两种允许

令 $N=2^n$ 为所有顶点报告数，$K_\partial$ 为五处全同、内部完全任意的报告集合，大小 $c_0$。相对于一个边界位置，其余四处原本都可以任选，于是 $N=16c_0$，见 [`sixteen`](Lean/FourteenRimSpaceSixteen.lean#L111)。

对任何顶点报告 $q$ 做两个试验。

* **可匹配**　存在 $p\in K_T$，使 $p+q\in K_\partial$。也就是边界只差一个共同位。记通过的 $q$ 的数量为 $M_T$。
* **通过交叉检验**　对任意 $r\in K_U$，有 $q^TA_\partial r=0$。记通过的 $q$ 的数量为 $O_U$。

可匹配一定通过检验。每个可匹配的 $q$ 能对应多少份 $p$？固定一份后，其余差值恰好遍历 $K_T\cap K_\partial$，有 $c$ 份。换次序，先挑 $p$ 再加任意五处全同的向量，得到

$$
c M_T=k_T c_0,\qquad M_T=2^{d_T} c_0.
$$

见 [`fiber`](Lean/FourteenRimSpaceOrth.lean#L121)、[`scale`](Lean/FourteenRimSpaceMatch.lean#L90)、[`volume`](Lean/FourteenRimSpaceVolume.lean#L90)。

## 二　怎样数通过检验的报告

在全部 $q$ 和所有 $r\in K_U$ 上对 $(-1)^{q^TA_\partial r}$ 求和。固定 $q$，恰在通过检验时留下 $k_U$，否则用一份反例平移 $r$，所有正负配掉。固定 $r$，恰在 $r\in K_\partial$ 时留下 $N$，否则翻动 $q$ 的一位配掉。故

$$
k_U O_U=N c,\qquad 2^{d_U} O_U=16c_0 .
$$

见 [`scalar`](Lean/FourteenRimSpaceOrth.lean#L96)、[`dual`](Lean/FourteenRimSpaceVolume.lean#L100)。合用 $M_T\le O_U$ 得 $2^{d_T+d_U}\le16$。等号成立，两个集合就完全相同。每份五位读数都能先放在某份没有约束的顶点报告上，再做这两个试验，见 [`compare`](Lean/FourteenRimSpaceMatch.lean#L116)、[`match_iff`](Lean/FourteenRimSpaceReport.lean#L111)、[`onto`](Lean/FourteenRimSpaceReport.lean#L127)。

所以当 $d_T+d_U=4$，一侧能否只亮一个点，恰好等价于另一侧能否强制它的两个邻点同值，见 [`tight_lock`](Lean/FourteenRimSpaceResult.lean#L106)。若位数没有用满，只能保证从左往右的推论。

## 三　为什么还少了奇数

从空表开始，每选一面，核重或者不变，或者前后相差四倍。无论四倍变大还是变小，模三都没有变化，故每个 $k$ 都同余于 $2^n$，不被三整除。见 [`congruent`](Lean/FourteenRimParityThree.lean#L103)、[`parity`](Lean/FourteenRimParityThree.lean#L115)。

现在 $k_T=2^{d_T}c,\ k_U=2^{d_U}c$，共享的 $c$ 也不被三整除。两式模三相等，故两指数同奇偶。这样，一旦交叉检验不足以确保可实现，至少还差两位。见 [`defect`](Lean/FourteenRimParityResult.lean#L111)。

## 四　充分性可能怎样丢失

在[示意图](paired-rim.html)上只选两张不相邻的面 F0、F2。左边有一簇 $0123$ 和单点 $4$，右边有两簇 $03$ 与 $124$。两边各读一份相对位。若把左边只亮在 $1,2$，它能通过右边全部报告的交叉试验，却不属于左边允许的报告。此时交叉检验容许的外观数为左边实际的四倍。这个例子也可以[手算](ring-six.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
