# 十四步里，两条十步记录能同时回来吗？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [起读与换色](three-views.md) · [十步与十二步](two-windows.md) · [连续三席](three-seats.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

固定一张图，读第 0 至第 14 帧。左边只问 D 点集，右边只问 AD／BC 分组。

$$
\boxed{D_0=D_{10}}\qquad\qquad\boxed{M_4=M_{14}}
$$

**这两件事不能同时发生。** [`incompatible`](Lean/ThirteenWindowsResult.lean#L32) 只用 [`film`](Lean/ThirteenWindowsFilm.lean#L39) 与边界消去律。没有假定第 0 帧和第 10 帧整张分组相同，也没有假定第 4 帧与第 14 帧 D 点集相同。整个证明不限制分组数、控制位和对边数。

每一帧都是同一张有限支撑图上的真着色。五圈在第 0 帧依次读作 $A,B,A,C,D$，每步按新起点对齐色名。形式条件只要求这条边界读法到第 10 帧。支撑中每一个点逐步满足 $B_{i+1}=D_i$、$C_{i+1}=B_i$。边界消去律要求任一反对称整数边权若在每个三角形上和为零，则在指定五圈上和为零。有向三角面表即可给出它。

## 一　九个信号就够定义边权

令 $D_i$ 同时表示“当前点在第 $i$ 帧是 D”这个命题。把同一点的九项记作

$$
(n,m,p,q,r,s,u,v,w)=(D_2,D_3,D_4,D_5,D_6,D_7,D_8,D_9,D_{10}).
$$

本节小写字母表示信号，不指五圈的座位。每三项连续的 $D_{i-2},D_{i-1},D_i$ 中至多一项成立，它们依次判定当前颜色为 C、B、D。全空即为 A。记 $a,h,k$ 依次为第 4、6、10 帧读 A，即 $nmp,pqr,uvw$ 三个窗口分别全空。见 [`film.three`](Lean/ThirteenWindowsInside.lean#L32) 和 [`Read`](Lean/ThirteenFourteenRead.lean#L8)。

对同一条边，两端不能在同一时刻都读 D，也不能在同一连续三项中都全空。还需要以下限制。

* **点。** $n,w$ 不能同真。若 $D_{10}$ 成立，则 $D_0$ 成立，故 $D_2$ 不成立。
* **边。** 第 4 帧若为 AD 两色，第 10 帧不能为 BD 两色。若第 4 帧为 BC 两色，第 10 帧不能为 AC 两色。下段给出理由。
* **面。** 在任何三角面的三个点处，至少一点满足 $n\lor w$。否则第 0 帧没有 D，第 2 帧没有 C 也没有 D，三点只能用 A、B。见 [`touch`](Lean/ThirteenFourteenTriangle.lean#L10)。

为证明边的第一条，若两点在第 10 帧都属于 BD，它们各自有 $D_9$ 或 $D_{10}$，所以都没有 $D_{11}$。若二者在第 14 帧仍同属 AD，都没有 $D_{12},D_{13}$。三项全空，两点在第 13 帧同为 A。

第二条中，若两点第 10 帧都属 AC，则各自没有 $D_9,D_{10}$。若第 14 帧都属 BC，则各自有 $D_{12}$ 或 $D_{13}$，从而没有 $D_{11}$。两点第 11 帧同为 A。两条都与相邻点异色冲突。见 [`Tail.at_thirteen`](Lean/ThirteenFourteenEnds.lean#L10)、[`Tail.at_eleven`](Lean/ThirteenFourteenEnds.lean#L17)、[`Line.ends`](Lean/ThirteenFourteenEnds.lean#L24)。

## 二　两组端点判据

组合使用如下四个命题。紧邻表示“且”，括号保留作用范围。

$$
\begin{aligned}
U_1 &= pw \lor nh \lor mv \lor (\neg n)rk,\\
V_1 &= nr \lor ((mh\lor aq)(\neg v)(\neg w)),\\
U_2 &= nh(\neg u) \lor mk \lor qv \lor (\neg m)(\neg n)(\neg q)u,\\
V_2 &= (m\lor n)u \lor rw \lor
(\neg m)(\neg n)(\neg q)(\neg r)(\neg u)(\neg w).
\end{aligned}
$$

定义 $x\to y$ 表示有一组 $j$ 使 $U_j(x)$ 与 $V_j(y)$ 同时成立。若两个条件都满足，只计一次。边权为

$$
W(x,y)=[x\to y]-[y\to x].
$$

见 [`Read.west`](Lean/ThirteenFourteenArrow.lean#L8)、[`Read.east`](Lean/ThirteenFourteenArrow.lean#L11)、[`Read.north`](Lean/ThirteenFourteenArrow.lean#L14)、[`Read.south`](Lean/ThirteenFourteenArrow.lean#L18)、[`arrow`](Lean/ThirteenFourteenArrow.lean#L22) 和 [`weight`](Lean/ThirteenFourteenBalance.lean#L10)。定义只读第 4、6、10 帧的颜色，中间信号用于验证相邻关系。

### 为什么在三角形内会抵消

[`follow`](Lean/ThirteenFourteenLaw.lean#L11) 从上述点、边、面条件推出

$$
x\to y\quad\Longrightarrow\quad
\text{在 } x\to z\ \text{与}\ z\to y\ \text{中恰有一个成立}.
$$

顺向的每一条标记都有唯一一条与它同起点或同终点的反向标记。反过来也是如此。这种配对只在同一张面内进行。两面共用一条边时，读数仍来自同一个函数，换读方向只改变边权的符号。由此得到 [`curl`](Lean/ThirteenFourteenBalance.lean#L17) 和 [`film.closed`](Lean/ThirteenWindowsInside.lean#L58)。路径可任意合流和复用。

## 三　边界留下两个单位

按五个物理点的原顺序，第 4、6、10 帧三次读数分别为

| 点 | $p$ | $q$ | $r$ | $s$ | $t$ |
|---|---|---|---|---|---|
| 三次读数 | CAA | DCB | ADA | BAC | ABD |
| 到下一点的边权 | 1 | 0 | 1 | 0 | 0 |

[`film.rim_sum`](Lean/ThirteenWindowsRim.lean#L53) 给出 2。边界消去律给出 0。两者矛盾。于是保持一个窗口的判据，就能在另一个窗口指出判据改变的顶点，见 [`moved`](Lean/ThirteenWindowsResult.lean#L39)、[`switched`](Lean/ThirteenWindowsResult.lean#L45)。

## 四　如何复核这条局部关系

寻找候选边权时使用了局部记录试算、稀疏线性方程和线性优化。正式证明将四个端点公式写在源码中，[`follow`](Lean/ThirteenFourteenLaw.lean#L11) 拆开一张三角面的逻辑条件并用 Lean 的命题推理验证。它只导入以 Std 为基础的两个局部模块。全图推理另行把每个条件从实际帧推出。没有导入试算列表、优化器证书或地图构型分类。Lean 仍然会做命题分支，本文没有给出完全免去局部逻辑分情况的证明。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
