# 六项面积如何算出一个四维量

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [升维的动机](higher-view.md) · [互动图](four-directions.html) · [奇体积的后果](odd-volume.md) · [回返](time-volume.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

## 一　从一张面开始

每个顶点在四个坐标下有同一个整数地址 $J(x)$。按面表给出的方向读一张面 $f=(x,y,z)$，取

$$
u=J(y)-J(x),\qquad v=J(z)-J(x).
$$

六项数固定依 $12,13,14,23,24,34$ 排列。令 $a_{ij}(f)=u_i v_j-u_j v_i$，这是对应平面上的二倍有向面积。单张面上的六项满足普吕克关系

$$
P(a)=a_{12}a_{34}-a_{13}a_{24}+a_{14}a_{23}=0.
$$

将每项的两个二阶行列式展开，所有乘积成对消去。见 [`plucker`](Lean/FourteenExteriorBasic.lean#L58)。这里四个坐标共用同一对 $u,v$。

## 二　从两张面到整张盘

对两组六项数定义

$$
V(a,b)=a_{12}b_{34}-a_{13}b_{24}+a_{14}b_{23}
          +a_{23}b_{14}-a_{24}b_{13}+a_{34}b_{12}.
$$

它是其次序互换仍同值的双线性形式。若 $a,b$ 分别来自面 $f,g$，这就是以 $u_f,v_f,u_g,v_g$ 为四行的行列式。这里说的四维体积始终取带方向的平行多面体体积，没有再除以阶乘。

$$
P(a+b)=P(a)+P(b)+V(a,b).
$$

见 [`polarized`](Lean/FourteenExteriorBasic.lean#L62)、[`symmetric`](Lean/FourteenExteriorBasic.lean#L67)、[`linear`](Lean/FourteenExteriorBasic.lean#L71)。对面表按项加入，写 $A=\sum_f a(f)$，则

$$
P(A)=\sum_{f<g} V(a(f),a(g)).
$$

这是 [`bill`](Lean/FourteenExteriorSum.lean#L50)。顺序按面表中的位置，只为保证每对出现一次。由于 $V$ 对称，调换面表的顺序不影响答案。

另一边，每个 $A_{ij}$ 都等于外圈上的和

$$
A_{ij}=\sum_{x\to y\ {\rm on\ rim}}
   \big(J_i(x)J_j(y)-J_i(y)J_j(x)\big).
$$

见 [`project`](Lean/FourteenExteriorRim.lean#L45)、[`exterior`](Lean/FourteenExteriorRim.lean#L58)、[`from_rim`](Lean/FourteenExteriorRim.lean#L63)。这一步只用面表内部边正反抵消。没有要求四个坐标产生一张无自交的几何图，也没有改变原图的平面邻接。

## 三　两种边界给出同一总量

把五个位置记作 $0,1,2,3,4$，下标按五循环。记 $D_i$ 是只在 $i-1,i+1$ 取一的模式，$A_i$ 是只在 $i,i+1$ 取一的模式。这里单下标表示二值模式，双下标 $A_{ij}$ 才是投影面积和。

| 按顺序取的四列 | 12 | 13 | 14 | 23 | 24 | 34 | $P$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $D_0,D_1,D_2,D_3$ | 1 | −1 | 1 | 1 | −1 | 1 | 1 |
| $A_0,A_1,A_2,A_3$ | 2 | 1 | −1 | 2 | 1 | 2 | 1 |

第一行见 [`gaps`](Lean/FourteenFourChartRim.lean#L55)、[`signed_gaps`](Lean/FourteenFourChartRim.lean#L64)，第二行见 [`neighbors`](Lean/FourteenFourChartRim.lean#L58)、[`signed_side`](Lean/FourteenFourChartRim.lean#L70)。内部坐标可以取任意整数，第二行的 Lean 定理直接容许这一点。第一行的专用定理把内部也取成二值，一般整数情形由 [`lift`](Lean/FourteenFourChartRim.lean#L48) 和 [`from_rim`](Lean/FourteenExteriorRim.lean#L63) 同理得到。

交换坐标顺序会影响有向总量的符号。按实际[四个时间窗口](time-volume.md)的顺序取值，结果变成负一。两者都强制出现一个[行列式为奇数的面偶](odd-volume.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
