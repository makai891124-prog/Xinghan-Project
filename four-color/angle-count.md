# 数清看不见的簇，怎样保证既不漏也不重

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [沿角画线](angle-paths.md) · [同一簇的权](whole-cluster.md) · [总和](angle-total.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

给定一批选面 $T$，把[接合规则](angle-paths.md)生成的类在真实的边上收集起来，每类只记一次。记总数为 $L$。从五处外点本位能看到其中一些，其余的数目记为 $I$。

**每一个类独立写一位，得到的恰好是 $K_D$ 中所有顶点报告，各一份。** 这里的独立性针对固定的 $D$。若再要求三角形非全同或顶点能够补成四色，就可能产生额外约束。

## 一　顶点和角怎样互译

记格子的值为 $M$。它代表 $p$，意思是五处本位值和外点的 $p$ 分别相同，每条真实边上又有

$$
p(x)\oplus p(y)=M(F_{xy})\oplus M(L_{xy}).
$$

这只要求边两头读出的差相同。内部角在不同面里完全可能给同一个顶点配上不同的值。

* 从 $p$ 到 $M$　利用核条件沿面建立角值，见 [`forward`](Lean/FourteenAngleFieldDefine.lean#L93)。
* 从 $M$ 到 $p$　相同的角值沿面接合，每个三角形三条边上的差异或为零，沿盘恢复顶点值。跨过入选边时的交换保证核条件，见 [`backward`](Lean/FourteenAngleFieldLift.lean#L77)。

两个方向的存在都还容许多种写法。计数要继续查重。

## 二　固定其中一份，另一份还可以改吗

固定 $p$，设 $M,N$ 都能代表它。从外圈一条边朝缺面的那一侧看，两个格子都由外点的本位给定。在同一个面中，已知一条边的两个格子相同，沿角走到下一条边就有一端相同，再用这一条边的差确定另一端。转向另一侧时，两份读数实施的是同一个交换。沿相邻面传播，便在所有真实的格子上相同。见 [`advance`](Lean/FourteenAngleFieldResult.lean#L82)、[`unique`](Lean/FourteenAngleFieldResult.lean#L97)。

反向固定这些格子。两份顶点报告在外点相同，每条边的差也相同，沿图的连通性传播就处处相同。有限盘之外统一置零，见 [`vertex`](Lean/FourteenAngleFieldVertex.lean#L87)。只收集真实边出现的类，还用到了 [`present`](Lean/FourteenAngleCountLabels.lean#L103)、[`injective`](Lean/FourteenAngleCountLabels.lean#L121)。于是 [`kernel_count`](Lean/FourteenAngleCountResult.lean#L101) 给出

$$
|K_D|=2^L .
$$

## 三　用同一个论证再数一遍

把五处本位所见的所有类合成一个，其他类原样保留。此时恰好选出五处全同的报告。写 $d$ 为外圈等价类数减一，$h$ 为外圈只含一个位置的类数。则

$$
L=I+1+d,\qquad c_T=2^{I+1},\qquad b_T=h\,2^{I+1}.
$$

这里 $c_T$ 数全同，$b_T$ 数四比一，亮暗两个方向都包括。见 [`plain_count`](Lean/FourteenInnerCountResult.lean#L103)、[`four_one`](Lean/FourteenInnerCountResult.lean#L114)、[`total`](Lean/FourteenInnerCountResult.lean#L120)。

对互补的选面 $T$ 和 $U$，早先已证全同数相等。由整数幂的严格递增性，现在得到 $I_T=I_U$，见 [`complementary`](Lean/FourteenInnerCountResult.lean#L126)。这只给出数目相同。它没有指定两侧的每一个内部类怎样对应。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
