# 转轴受阻时，至多四条方向约束就能见证

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [共同转角](common-frame.md) · [本批索引](origin-notes.md) · [三次会面](three-regions.html) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

考虑有限个整数向量构成的表 $L$。要为它们找到一个共同方向 $b$，要求

$$
b\ne(0,0),\qquad b\cdot p\ge0\quad(p\in L).
$$

这是暂停时最后完成的一项推导。**如果不存在这样的非零整数方向，至多四条表内约束就足以见证失败。** 精确的两种阻碍见 [`test`](Lean/FourteenDirectionConeTest.lean#L67)，规模上界见 [`small`](Lean/FourteenDirectionConeTest.lean#L70)。这里的四条是约束向量的数目，与四色中的四种颜色没有数值上的推论关系。

## 这些向量从哪里来

在[全图选转角](common-frame.md)的次序条件中，若第一根轴要求 $p$ 在负侧、$q$ 在正侧，便有 $b\cdot(q-p)\ge0$。若第二根轴方向为 $Jb=(-b_2,b_1)$，同样一对要求给出 $b\cdot(-J(q-p))\ge0$。这样可把两根轴的次序条件放在一张表里。这一步是坐标展开。Lean 分别证明了次序条件与下面向量表的判据。

## 两种阻碍

记 $[p,q]=p_1q_2-p_2q_1$。

* 三个向量可排成 $p,q,r$，使 $[p,q],[q,r],[r,p]$ 都严格为正。
* 四个向量可排成 $p,q,r,s$，使相邻的四项 $[p,q],[q,r],[r,s],[s,p]$ 都严格为正，而且 $[p,r]=[q,s]=0$。这时两对对边方向分别相反，长度可不同。

三项的情况利用下式

$$
(b\cdot p)[q,r]+(b\cdot q)[r,p]+(b\cdot r)[p,q]=0.
$$

若各点积非负，每项都要为零。前两个方向线性独立，只有 $b=0$ 才可能。四项的情况，两对反向约束也会把两个独立方向的点积都压到零。见 [`triple`](Lean/FourteenDirectionConePlane.lean#L50)、[`independent`](Lean/FourteenDirectionConeObstruction.lean#L25)、[`no_three`](Lean/FourteenDirectionConeTest.lean#L58)、[`no_four`](Lean/FourteenDirectionConeTest.lean#L62)。

## 为什么没有别的失败方式

假如没有可用方向。表内必有一个非零 $p$。若所有向量都在它所在直线的同一闭侧，垂直于 $p$ 朝该侧的向量就可用。因此能取到 $[p,q]>0$ 和 $[s,p]>0$。

在满足 $[p,q]>0$ 的开半平面中，选最靠逆时针末端的 $q$，使该半面内每个 $u$ 都满足 $[u,q]\ge0$。在这同一个开半面里，角度次序的传递性可以只用行列式证明。对有限表逐个插入选择，见 [`order`](Lean/FourteenDirectionConePlane.lean#L55)、[`trans`](Lean/FourteenDirectionConePlane.lean#L73)、[`outer`](Lean/FourteenDirectionConeOuter.lean#L18)。

把 $q$ 顺时针转直角，也不能成为可用方向。因此有 $r$ 满足 $[q,r]>0$。由 $q$ 的选择得 $[r,p]\ge0$。于是找到 $p,q,r,s$，见 [`witness`](Lean/FourteenDirectionConeOuter.lean#L57)、[`impossible`](Lean/FourteenDirectionConeObstruction.lean#L39)。

若 $[r,p]>0$，前三个已经严格环绕。若 $[r,p]=0$，则 $[r,s]>0$。再看 $[q,s]$ 的符号。为正取 $p,q,s$，为负取 $r,s,q$，为零时剩下的正是两对反向约束。见 [`extract`](Lean/FourteenDirectionConeTest.lean#L36)。

这个证明没有计算平面图的构型分类。它检验的是已经指定好本次参与者、目标符号和共同标架要求后，转向自由度是否还够用。对所有平面图构造一套跨边相容的选择，仍是未完成的部分。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
