# 只让每张表报一个平方和

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [同一张平面](same-plane.md) · [四处位置](four-slots.md) · [除去公共因子](five-valuation.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

[前一回](empty-place.md)允许空位报任意名字。为了能加减，现在把每个实际顶点的报告取为整数。三个顶点的值为 $a,b,c$ 时，给空位写 $-(a+b+c)$。这规定了和的零点，使每张四项表的和都为零。

令

$$
E(a,b,c)=a^2+b^2+c^2+(a+b+c)^2
=(a+b)^2+(b+c)^2+(c+a)^2.
$$

第二种写法只在三条边上取和再平方。见 [`edge_form`](Lean/FourteenMomentsFactor.lean#L40)。

## 一　为什么只保留一个数也能还原

相邻两张表已经共用 $a,b$，相减有

$$
E(a,b,c)-E(a,b,d)=2(c-d)(a+b+c+d).
$$

若两张表的平方和相同，或者 $c=d$，或者 $c=-(a+b+d)$。后者正是第三点等于对面空位。两个分支对应[直连和交叉](four-slots.md)，允许两者同时发生。见 [`factor`](Lean/FourteenMomentsFactor.lean#L45)、[`same`](Lean/FourteenMomentsFactor.lean#L50)。

因而只要所有三角形相接且平方和相同，所有四项表就只相差排列。把四项分别代入**任意同一个整数值函数**再相加，所得总量也相同，见 [`four_terms`](Lean/FourteenMomentsFactor.lean#L73)、[`all_weights`](Lean/FourteenMomentsResult.lean#L26)。此处没有从一般的均值、方差推出完整分布。是共用两项这一事实把剩余自由数减少到了两个。

## 二　只给出平方和，哪里会失败

给整张图各点都写 $1$，每张表都是 $1,1,1,-3$，平方和统一为 $12$，并没有分出四个名字。若允许任意统一数值，就须再要求某一张表四项互异。带着这个条件，在每条边都被三角形覆盖且各三角形能沿共边走通的图上，存在这样一份整数表恰与可四色等价。全称版本见 [`four_iff_moments`](Lean/FourteenMomentsResult.lean#L56)。

## 三　选择一个会拒绝重号的值

把四个名字编码为 $1,-1,2,-2$。它们的和为零，平方和为 $10$。任何合法着色都能逐面实现这个值，见 [`ten`](Lean/FourteenMomentsNames.lean#L61)。

反过来，逐面只要求

$$
 (u_x+u_y)^2+(u_y+u_z)^2+(u_z+u_x)^2=10.
$$

每个 $u$ 是全图共用的整数，**不再要求任何一张表预先四项互异**。对每条边都在三角形里的图，这已经足够，见 [`fixed`](Lean/FourteenOrdersResult.lean#L57)。甚至只要右端是 $10d^2$，且 $d$ 为非零整数即可。每张三角形的 $d$ 也可各自不同，见 [`changing`](Lean/FourteenOrdersResult.lean#L65)。

原因在于 $10d^2$ 恰好含奇数个因子五。读出每个顶点除尽五之后的第一位，就能排除同值。下一篇[给出算术证明](five-valuation.md)。若换成任意实数，所有点都取 $\sqrt{5/6}$ 就使 $E=10$。顶点值允许取在哪个数域里，是这个命题不可省略的条件。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
