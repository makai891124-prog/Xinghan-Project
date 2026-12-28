# 精确等长的时候，三个坐标中可以扔掉哪一个

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [平面与格点](same-plane.md) · [互动](planes.html) · [二进制多层](scale-powers.md) · [三进制多层](three-layers.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

取三维整数点 $P_x$ 和共同非零整数 $d$。要求每条原边 $xy$ 都有

$$
 \|P_x-P_y\|^2=2d^2.
$$

实际位置是 $P_x/d$。只要使用共同分母，允许 $d$ 取负不影响结论。对整点差的平方和，先有一个不需要等长的小事实。

## 一　从三项平方和读回两位

记整点坐标差为 $(a,b,c)$。每个整数的平方除以四所得余数恰为其奇偶，所以

$$
 (a^2+b^2+c^2)\bmod 4=(a\bmod2)+(b\bmod2)+(c\bmod2).
$$

右边最多为三，毋须再取模。若为二，三项差中恰好两项为奇数。**事先选定任意两根坐标轴，至少有一根能读出不同的奇偶。** 见 [`residue`](Lean/FourteenLatticeRead.lean#L47)、[`any_two`](Lean/FourteenLatticeRead.lean#L70)。

若平方和被四整除，则三个坐标差全是偶数。把两个端点的每个坐标都除二取下整，差恰好减半，平方和恰好除四。注意两个端点的原坐标可以都是奇数或都是负数。只要余数相同，欧几里得商相减仍正确。见 [`reduce`](Lean/FourteenLatticeDrop.lean#L24)、[`quarter`](Lean/FourteenLatticeDrop.lean#L32)。

把共同分母 $d$ 中的因子二除尽，共 $k$ 次。原平方和 $2d^2=4^k(4b+2)$。先逐点下移 $k$ 层，再读任意两轴的奇偶。每条边都在这一层被区分，见 [`expose`](Lean/FourteenLatticeLevel.lean#L51)、[`shared`](Lean/FourteenLatticeResult.lean#L42)。

## 二　反过来摆出四个点

把两位 $u,v$ 写成 $(u,v,u\oplus v)$。若两位中恰有一位改变，末位也变。若两位一起改变，末位保持。任意异名之间都恰有两项相差一，平方长为二。于是所有可四色的图都能用这四个点表示。见 [`unit`](Lean/FourteenLatticeDrop.lean#L62)、[`metric`](Lean/FourteenLatticeResult.lean#L70)。

非邻点允许重合是实质条件。上述构造只使用四个位置。没有要求把任意一张图按给定平面嵌入实现为无交叉等长图。

## 三　再要求落在同一个平面

在 $z=0$，第一节中两个奇数只能是前两项。读任一项的奇偶就够了。反向用 $(0,0,0)$ 与 $(1,1,0)$。所以精确等长恰好对应可二色，见 [`horizontal`](Lean/FourteenThreeScalesResult.lean#L63)。

在 $x+y+z=0$，若点差为 $(a,b,-a-b)$，平方长为 $2(a^2+ab+b^2)$。模三时 $a^2+ab+b^2\equiv(a-b)^2$。共同分母不被三整除时，投影到第一坐标减第二坐标，取模三即可。分母含三因子时，沿[两轴交换的读法](three-layers.md)下移。因为全部边的平方长同为 $2d^2$，所需层数仍然相同。反向只用等边三角形 $(0,0,0),(1,0,-1),(0,1,-1)$。精确等长恰好对应可三色，见 [`tilted`](Lean/FourteenThreeScalesResult.lean#L49)。

## 四　这同四色问题的关系

一般四色命题等价于所有有限平面图都能取到一份三维有理等长表示，见 [`four_iff_metric`](Lean/FourteenLatticeResult.lean#L82)。这一步的难点是把**同一张图上所有边**同时实现。给每条边独立选一个正四面体或独立旋转坐标轴，均未给出一套共享的顶点位置。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
