# 两份指定和一条路

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [为什么有四项](four-slots.md) · [动手改报告](wheel.html) · [不预先定名](free-symbols.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

用[前篇](four-slots.md)的原图和全部三角形。固定一个三角形 $(x_0,y_0,z_0)$。给它的三个顶点指定 $0,1,2$。写 $B_{xyz}$ 表示三角形 $xyz$ 的报告，要求与读三点的次序无关，且 $B_{x_0y_0z_0}=3$。允许填写任意自然数，先没有上界。

## 一　失败证据

取任何两个共边三角形 $xyz,xyw$。

| 条件 | 在实际顶点上做的事 |
| --- | --- |
| $B_{xyz}=B_{xyw}$ | 在第三点 $z,w$ 之间连一条等值线 |
| $B_{xyz}\ne B_{xyw}$ | 给 $z$ 指定 $B_{xyw}$，给 $w$ 指定 $B_{xyz}$ |

把初始三份指定也算进去。**冲突**就是两份不同的指定，其接收点之间有等值路。两点相同可以取长度零。路只沿等值线，不沿所有原边。线可以交叉，纸上的交点不产生任何连接。若两路在真实顶点相遇，拼接一条和另一条的逆路，便得到同样的证据。精确定义见 [conflict](Lean/FourteenPinsConflict.lean)，两种读法等价见 [`unique`](Lean/FourteenPinsConflict.lean#L51)。

## 二　路查完以后会不会还有谁根本没收到消息

不会。起始三角形的三点都已收到。沿共边跨到邻面，两个点仍在，新的第三点或由旧的第三点传来名字，或由旧面的报告直接指定。于是走遍全部三角形后，每个与边相接的点都有来源。即使有冲突也成立。见 [`total`](Lean/FourteenPinsTotal.lean#L42)。

若没有冲突，这些来源只给出一个答案 $u_x$。从任意一张表过到下一张，

$$
 [u_x,u_y,u_z,B_{xyz}]
 \quad\longrightarrow\quad
 [u_x,u_y,u_w,B_{xyw}]
$$

前两项不动，后两项或者不变或者交换。因而所有表都是 $[0,1,2,3]$ 的排列。特别地，任何出现在图上的报告自动小于四。见 [`law`](Lean/FourteenPinsRoot.lean#L42)、[`bound`](Lean/FourteenPinsRoot.lean#L53)。

反过来，若每张表真的有这四项，去掉公共的两个点，余下两项作为带重数的无序对相同。于是每条等值线与每份指定都必须被遵守，任意长的等值路都不可能连接不同的指定。且所有与边相接的顶点只有一种答案。见 [`sides`](Lean/FourteenPinsFill.lean#L46)、[`exact`](Lean/FourteenPinsFill.lean#L70)、[`only`](Lean/FourteenPinsFill.lean#L64)。

## 三　怎样从已有颜色返回

任取一份合法四色，先在起始三角形校准一次。每面把三个点没用的名字写成自己的报告。上面两项消去的推导保证不会发生冲突。这一步允许任意选择起始面。故对任意固定的起始面，

$$
G\text{ 可四色}\quad\Longleftrightarrow\quad
\text{存在一份经过这次校准且没有冲突路径的报告。}
$$

见 [`fixed`](Lean/FourteenPinsResult.lean#L45)，全称版本见 [`four_iff_pins`](Lean/FourteenPinsResult.lean#L55)。

## 四　试着用这件工具

看[五角轮](wheel.html)。第一张校准 $O,P,Q$。若五项全为 $3$，在共边 $OT$ 处有 $S=P$，在 $OR$ 处有 $Q=S$，于是起始指定 $1,2$ 沿 $P,S,Q$ 相撞。从末两项一起改到 $1,2$，空位读数成为 $3,3,3,1,2$。这时仍有 $P=R,\ Q=S$，其余三处指定相容。逐张读回就是 $O=0$，外圈 $1,2,1,2,3$。

“任意自然数”只拓宽了提出候选报告时的范围。已知一张报告后，上面的检验能找到答案或一条反证路径。怎样主动选出一张成功报告，尤其怎样修一条冲突路又不让别处出现新冲突，仍是一般证明的难点。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
