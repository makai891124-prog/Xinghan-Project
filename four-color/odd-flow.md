# 奇度点的奇偶沿哪些边传递

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [一位判据](binary-field.md) · [翻一批点](change-field.md) · [四根交叠](four-root-current.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

从原图中任意圈起一批内点 $H$。它可以不连通，可以只取一个点，也可以切穿许多簇。问它里面有几个奇度点，只要读穿出它的边就能知道奇偶。通常的握手计数会让我们数全部穿出边。一份合法着色还允许我们只读其中很特别的一部分。

**判据**　固定一份删点图的合法着色 $g=(\mu,p)$。每条内边看两次。

- 端点的第一位 $\mu$ 是否相同？
- 两侧三角面的第三点，完整颜色是否不同？

两次都回答“是”的边才留下，称为这里的非零边。**只数留下的穿出边，奇偶与 $H$ 内奇度点数一致。** [`live`](Lean/FourteenOddFlowResult.lean#L68) 给出逐边判定，[`odd_boundary`](Lean/FourteenOddFlowResult.lean#L56) 给出整体同余。特别取 $H$ 为一个内点，便看到每个内点处的非零边条数与其度数同奇偶。

## 一　逐面等式

将五圈外的中心删去。取一个有向边 $xy$，按面表的朝向读第三点 $z$，记

$$
l_{xy}=[\mu_x=\mu_y]p_z .
$$

内边的反向读到 $w$。定义 $J_{xy}=l_{xy}-l_{yx}$。若 $\mu_x=\mu_y$，第三点的第一位都被迫取反，因此两份第二位不同恰好是两份完整颜色不同。$J$ 取 $-1,0,1$。这个符号随取向和位的选择而变。

给每个点一个测试值 $h_x=[x\in H]$。在无向边上另记一个数

$$
B_{xy}=
\begin{cases}
h_x+h_y & \mu_x=\mu_y,\\
h_xp_y+h_yp_x & \mu_x\ne\mu_y .
\end{cases}
$$

对一张三角面，把唯一的同值边读作 $xy$，于是 $p_x+p_y=1$。逐项代入得到精确的整数等式

$$
B_{xy}+B_{yz}+B_{zx}
=h_x+h_y+h_z+(h_x+h_y)p_z.
$$

最后一项也就是在面上加三项 $(h_i+h_j)l_{ij}$。这一步见 [`face_formula`](Lean/FourteenOddFlowLocal.lean#L61)。这里若把同一顶点在不同三角面中的读数当作独立变量，下一步就会失效。

## 二　沿同一条边对齐两份读数

把所有面的等式相加。左边内边各出现两遍，五圈端点的 $h$ 都为零，所以总和为偶数。右边的角数之和正是 $\sum_{x\in H}\deg(x)$。其余项沿两侧配对。模二下加减一致，得到

$$
\#\{x\in H:\deg(x)\text{ 为奇数}\}
\equiv
\sum_{xy\ \text{内边各取一向}}J_{xy}(h_x-h_y)\pmod 2 .
$$

见 [`even_total`](Lean/FourteenOddFlowPair.lean#L49)、[`pair`](Lean/FourteenOddFlowPair.lean#L63)、[`response`](Lean/FourteenOddFlowResult.lean#L48)。翻转内边取向，两因子同时改号，整数乘积也不变。**等式保障的是奇偶**，没有把模二结果提升为整数守恒。

## 三　也可先指定一组边，再选第一位

忘掉 $g$，在内边各取一个方向写整数 $W$。只要求对所有不碰五圈的 $H$ 都满足上面最后一式，并且非零项的端点同值。那么只要每张面都有两值，第二位必能补出。

理由很短。取 $H$ 为任一内簇，非零边都走不出它，右侧全为零。用[一位判据](binary-field.md)即可。反过来，从任意补出的着色按本篇第一节提取 $J$。因此这是充要条件，见 [`extension`](Lean/FourteenChangeFieldCriterion.lean#L99)。允许不同的边表承载同一份奇偶要求。这里每条边上只用到整数的奇偶。

在图论语言里，选出奇数权边，就要求所选边子图在每个内点的度数奇偶符合指定值，五圈上自由。这与 $T$-join 的边界条件相近。额外要求是，还要找一位标价让这些边两端同值，并让每张面同时看到两值。两件事各自能做到，仍需证明能在同一张图上一起做到。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
