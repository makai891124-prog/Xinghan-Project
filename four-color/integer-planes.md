# 法向量怎样决定一层是一位还是两位

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [三维读数](scale-powers.md) · [平面对照](same-plane.md) · [换成三进制](three-layers.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

让所有整点都在平面 $N\cdot P=0$，其中整数法向量 $N=(A,B,C)$ 至少有一个奇数分量。若三个分量都偶，可先在同一平面方程中约去共同因子二，非零整数法向量经过有限次可满足此要求。

沿用[前篇的距离层](scale-powers.md)。在指定的 $n$ 个二进制层里，每条原边的平方长可以取其中任一层的值。

| 法向量 | 每层能分出的名字数 | $n$ 层能表示的图 |
| --- | --- | --- |
| 三项全奇 | 四 | 恰为可用至多 $4^n$ 色的图 |
| 有奇有偶 | 二 | 恰为可用至多 $2^n$ 色的图 |

两种情况和完整图下界见 [`exact`](Lean/FourteenSectionPlaneResult.lean#L61)、[`sharp`](Lean/FourteenSectionPlaneResult.lean#L68)。

## 一　算清楚一层能看到什么

先设某条边的平方长除四余二。坐标差 $(a,b,c)$ 的奇偶只能有两个一。平面又要求 $Aa+Bb+Cc=0$。故对应两个一的法向量分量必须同奇偶。

若有奇有偶，三项中只有一对同奇偶。固定这一对中的任意一个坐标，合格边总改变它的奇偶。这个选择一开始就可以做，不依赖某条边。见 [`first`](Lean/FourteenSectionPlaneOne.lean#L32)、[`second`](Lean/FourteenSectionPlaneOne.lean#L40)、[`separates`](Lean/FourteenSectionPlaneOne.lean#L51)。

若三项全奇，模二的平面条件允许全部三种差异。任取两轴的上界还在。模二允许，是否就真能放在原来的整数平面上？

## 二　从模二的平面回到真实整数平面

选一根坐标单位向量 $H$，使 $N\cdot H$ 为奇数。对任何满足 $N\cdot P$ 为偶数的候选点，构造

$$
P'=(N\cdot H)P-(N\cdot P)H .
$$

逐项相乘可得 $N\cdot P'=0$，并且三个坐标奇偶全保持。见 [`inside`](Lean/FourteenSectionPlaneLift.lean#L37)、[`preserve`](Lean/FourteenSectionPlaneLift.lean#L49)。

三项全奇时，[四面体的四个候选点](rational-points.md)都能这样提升。混合奇偶时，只取原点和一个在同奇偶的两项上写一的点。这两处也能提升。于是两种上界各自都能达到。见 [`two`](Lean/FourteenSectionPlanePack.lean#L32)、[`four`](Lean/FourteenSectionPlanePack.lean#L47)。提升后的平方长可以改变，这里要求的是对四的余数。

## 三　下移时要小心

如果两个点的坐标都逐项除二取下整，它们**未必还在原平面上**。但若当前边的平方长被四整除，三个差量全是偶数。两个点下移后，差向量正好是原差向量一半，仍与 $N$ 垂直。所以对这一对，下移后依然能使用第一节的判断。Lean 特意证明法向量对两点的读数相等，见 [`stay`](Lean/FourteenSectionPlanePlane.lean#L48)。

逆向构造时，在各层放入第二节得到的代表点，乘对应的二次幂再相加。线性平面封闭，最低不同层提供所要求的边长读数。见 [`stays`](Lean/FourteenSectionPlanePack.lean#L58)、[`builds`](Lean/FourteenSectionPlanePack.lean#L67)、[`low_layer`](Lean/FourteenSectionPlaneBits.lean#L33)。

这里固定的是整个整数格。一同旋转平面、全部格点和基轴，所有原有差异当然保留。只在固定格里改变允许点所在的平面，可能改变格点与平面的相接结构。这正是比较上述两行所需的前提。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
