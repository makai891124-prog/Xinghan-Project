# 先只给每个点写一位

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [从标价场出发](frame-fields.md) · [同值簇的开关](relative-fields.md) · [沿边传递奇偶](odd-flow.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

设想我们站在一张图里面。眼前一簇点全亮，另一簇全暗。若把两簇各看成一颗点，簇内相邻两点还得互相区别的要求就消失了。到底要把哪一份信息带到下一层，才能保证还原时不丢东西？

在这里，每簇只要带走**一个奇偶数**。这句话有明确的前提。我们在项目从一般问题归约出的三角面圆盘上工作，删去了中心，给定圈上五个邻点的次序。每条真实边由面表覆盖，每条内边两向各出现一次，圈边只出现一次。还用到了[圆盘上的积分定理](local-integrals.md)。绕洞或改变曲面时，下面的论证不能原样搬走。

## 一　先给出可以动手试的命题

给删点图写一位 $\mu(x)\in\{0,1\}$。沿边只能走到同值点，所有从一个点走得到的点合成一簇。没有碰到五圈的簇叫内簇。度数取这张**删点图**上的全度数，包括通向另一种值的邻边。

1. 五圈上恰有一个点为 1。
2. 每张三角面同时看得到 0 和 1。
3. 每个内簇里的奇度点数为偶数。

**存在这种一位标价，等价于能在全图补回中心并完成四色。** [`equivalence`](Lean/FourteenOneSeatResult.lean#L38) 处理单张圆盘。[`four_iff_binary`](Lean/FourteenOneSeatResult.lean#L50) 把要求放回 [一般有限图的归约](real-reduction.md)。没有给出每张圆盘上都能找到这一位的证明。

为什么第一条恰到好处？假如第二位也已恢复，五圈取 1 的那个点只占了两种候选颜色中的一种，中心就用另一种。反过来，已有全图着色，五圈避开中心色，奇圈至少用三色，每个颜色至多出现两次，所以重数是 $2,2,1$。把只出现一次的颜色和中心色一起编入第一位为 1 的一侧即可。见 [`unique`](Lean/FourteenOneSeatPoint.lean#L68)、[`split`](Lean/FourteenOneSeatLabel.lean#L58)、[`fill`](Lean/FourteenOneSeatLabel.lean#L69)。

对照[九点图](moving-path.md)的丙，把 $B,D$ 放在 1 侧，五圈上只剩 $Q$ 亮。内点中的 $I,V$ 都亮，但它们之间没有边，这两个单点簇各有四条邻边。$U,W$ 所在的暗簇能沿边碰到五圈。第二位能补出来，恰好可以把中心放回去。

## 二　为什么只读内簇就够

[`extend_iff`](Lean/FourteenClusterParityResult.lean#L65) 比上面的命题更自由。先任意给定 $\mu$，暂时忘掉第一条，**第二、三条恰好判定能否补出某个第二位**。这里也没有要求第二位在五圈上取预定的值。若再给它指定边界读数，就要另外检查相容性。

直接的说法是看每个同值簇能否二染色。现在想把这件事化成只需原图度数的计数。

先给每条无向边一个数 $w_{xy}$，模二读它。它表示第二位在此是否不同。同值边的 $w$ 必为 1，异值边可调。每张面要求

$$
w_{xy}+w_{yz}+w_{zx}\equiv0\pmod 2.
$$

这样写有两层理由。已经着色，绕面当然会回到原值。反过来，沿任意闭路的相容性由圆盘积分给出，因此逐面相容就能恢复全图的第二位。见 [`lift`](Lean/FourteenFaceParityColor.lean#L56)。

要看这些方程有没有冲突，选出一批面。如果选中面的一条异值边出现，反向的那条也必须出现，就称这批面对异值边闭合。把方程加起来，所有可调项成对消掉。每张面有三个边位，故面数必须为偶数。

这个检查也充分。若有一条只出现一次的异值边，暂时去掉带它的那张面，解完其余方程后用该边调回。若全部闭合，去掉任一面，回来时它的方程已由其余方程与偶性推出。[`induction_step`](Lean/FourteenBinaryRowsResult.lean#L35) 和 [`extension`](Lean/FourteenBinaryRowsResult.lean#L60) 把这个消元过程写成按面数的归纳。无需制作图形分类表。

## 三　把一批面的计数改写成一簇点的计数

第二条使每张面恰有两条异值边。闭合面集将自己用到的异值边同时标出。在每张三角面上，两条都标或两条都不标。由[相对开关](relative-fields.md)，能恢复一个新的测试位 $h$，它在同值边上保持，在标出的边上改变，并且五圈都取 0。闭合面集正是 $h$ 取值混合的面。见 [`detect`](Lean/FourteenFaceParityDetect.lean#L72) 和 [`count_eq`](Lean/FourteenFaceParityResult.lean#L29)。

令 $H=\{x:h(x)=1\}$。它是若干内簇之并。把所有面上 $h$ 为 1 的角数相加，每个内点出现 $\deg(x)$ 次。每个混合面有两条跨越 $H$ 的边。在一张面上，跨越边数加上两倍的全在 $H$ 内的边数，恰是两倍的选中角数。所有全在 $H$ 内的边在面表里都出现两遍。合起来就有

$$
\#\{\text{混合面}\}
\equiv\sum_{x\in H}\deg(x)
\equiv\#\{x\in H:\deg(x)\text{ 为奇数}\}\pmod2.
$$

见 [`mass`](Lean/FourteenFaceParityMass.lean#L75)、[`census`](Lean/FourteenClusterParityCensus.lean#L75)、[`residue`](Lean/FourteenClusterParityResult.lean#L35)。反向看，已有第二位时，每张 $h$ 混合面上两条跨边恰有一条改变第二位，跨边成对出现，故混合面有偶数张。见 [`actual`](Lean/FourteenFaceParityNecessary.lean#L74)。逐个剥去互不相交的内簇，便得到单簇判据 [`by_piece`](Lean/FourteenClusterParityBreak.lean#L63)。

这也说明了为什么整张图的奇度点总数为偶数帮不上忙。我们在剥掉一部分观测量之后，要保留的是**每一个不能把差额送到边界的连通簇各自的余数**。下一篇把这个余数放回真实边上，看它怎样移动。

[改为读有向面的整数和](face-cuts.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
