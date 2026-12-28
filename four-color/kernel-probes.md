# 只读两点能留下什么

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [主文](kernel-field.md) · [三角网的精确计数](triangle-count.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

让观察者预先选一组顶点 $T$。每个点按第一位报出 $(-1)^{p_x}$，只保留这一组的乘积 $\chi(p)$。若把两份读数异或，乘积也相乘。以下证明适用于任意满足 $\chi(p+q)=\chi(p)\chi(q)$、只取正负一的函数。

## 一　这一次筛的是整张核

对一个边集 $D$，若核中每个 $p$ 都给正号，就保留这一项。只要有某个 $r$ 给了负号，按 $p\mapsto p+r$ 配对，核上求和就会全部抵消。见 [`shift_kernel`](Lean/FourteenProbesCharacter.lean#L58)、[`eliminate`](Lean/FourteenProbesCharacter.lean#L79)。于是

$$
C_\chi=\sum_{D\subseteq E}(-1)^{|D|}[A_D\mathbf1=0]\,|\ker A_D|\,
[\forall p\in\ker A_D,\ \chi(p)=1]
=\sum_p \chi(p)S_p .
$$

由于各簇 $S_p$ 非负，$-Z\le C_\chi\le Z$。若算出任意非零的一项，就知道图可以四色。这里包含恒取正号的函数，它读出 $Z$ 本身。存在某个非零系数并没有因此变得显然。见 [`exact`](Lean/FourteenProbesBound.lean#L39)、[`bound`](Lean/FourteenProbesBound.lean#L64)、[`probe`](Lean/FourteenProbesBound.lean#L76)。

## 二　同号与同色

只读 $x,y$ 两点。第一位相同给正号，不同给负号。核上全部给正号，就是整张核都迫使 $p_x=p_y$。记所得系数为 $C_{xy}$，见 [`same`](Lean/FourteenPairReadingProjections.lean#L58)。

现在接回三角网。一次合法四色写成 $(p,q)$。在同一对点上分别读 $p,q,p+q$。两个四值名相同时，三次都给正号。名字不同时，两次负号，一次正号。因而三次之和为

$$
4[\text{两点同色}]-1 .
$$

交换两位和把一位加到另一位，都是全体合法着色上的置换。因此这三种读数的总和各自相同，无须把三个投影当成独立随机变量。见 [`identify`](Lean/FourteenPairReadingProjections.lean#L51)、[`swap`](Lean/FourteenPairReadingProjections.lean#L69) 和 [`shear`](Lean/FourteenPairReadingProjections.lean#L77)。

记 $N_{xy}$ 为两点同色的合法着色数。把单份等式相加再用上一节的计数，得到

$$
4^n(3C_{xy}+Z)=2^{m+1}\,4N_{xy}.
$$

这就是 [`together_count`](Lean/FourteenPairReadingCount.lean#L71)。直接推出 $3C_{xy}\ge -Z$。若 $xy$ 是原图的一条边，$N_{xy}=0$，所以 $3C_{xy}=-Z$，见 [`edge`](Lean/FourteenPairReadingResult.lean#L50)。所有旧边都给出同一个量。要听见新信息，可以看看删点后允许同色的两处。

[五条对角线怎样合起来](five-diagonals.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
