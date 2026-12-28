# 闭合图形中，什么量随原点抵消

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [移动标架](moving-origin.md) · [符号回返](walking-closure.md) · [原点实验](origin-walk.html) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

闭路带来两种不同的抵消。第一种是同一量的终值减初值。第二种是变换原点后，变化恰好能写成终值减初值。第二种允许原来那个积分本身非零。

## 逐点相减

设 $p_0,\ldots,p_n=p_0$ 为任意闭折线， $F$ 是同一个单值函数。则

$$
\sum_i (F(p_{i+1})-F(p_i))=0.
$$

见 [`cancel_line`](Lean/FourteenContourLoop.lean#L33)、[`zero`](Lean/FourteenContourLoop.lean#L41)。把 $F$ 取成固定坐标架的任意一个坐标，得到闭路上该坐标的总增量为零。

## 先用同一个原点绕一圈

写 $p_i=(x_i,y_i)$，原点 $o=(a,b)$。取

$$
W_o=\sum_i (x_i+x_{i+1}-2a)(y_{i+1}-y_i).
$$

在折线上它等于 $2\oint(x-a)\,d(y-b)$。展开每段，除去行列式 $x_i y_{i+1}-y_i x_{i+1}$，剩下的是函数 $xy-2ay$ 的终值减初值。因此 $W_o$ 与原点无关，等于有向面积的两倍。平移后的逐段行列式之和也一样。见 [`elementary`](Lean/FourteenContourLoop.lean#L44)、[`translate`](Lean/FourteenContourLoop.lean#L64)、[`same`](Lean/FourteenContourLoop.lean#L72)。

正交旋转保留行列式。Lean 中用非零整数向量 $r$ 代替单位向量，面积同时乘 $r_1^2+r_2^2$，见 [`rotated`](Lean/FourteenContourResult.lean#L25)。[互动图](origin-walk.html)把这个正比例除掉，每一次闭路都使用当前时刻同一架坐标。

## 若每条边开始时都可以另换原点

令第 $i$ 段的原点横坐标为 $a_i$，一段内固定。由上式逐段展开，多出来的是

$$
-2\sum_i a_i(y_{i+1}-y_i).
$$

一般不能指望这项为零。在三角形 $(0,0),(4,0),(0,3)$ 上，固定任意一个原点，得到 $12$。每一段改用自己的起点作原点，则得到 $-12$。两式相差 $-24$。见 [`example_area`](Lean/FourteenContourLoop.lean#L76)、[`moving_example`](Lean/FourteenContourResult.lean#L45)。[`correction`](Lean/FourteenContourResult.lean#L38) 处理由段起点决定原点的情形。逐次任意选择也有同样的逐段展开式。

## 回到符号

几何坐标的总位移为零，可以直接利用。带面积的积分需要分辨固定标架和跳动标架。至于在不同标架间读出的离散符号，还需要一个明确的换算规则。[每条边上的相对转移](walking-closure.md)给出了这样的规则，回返要求总和是四的倍数。即便曲线已经闭合，符号是否闭合仍然要由这个规则检查。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
