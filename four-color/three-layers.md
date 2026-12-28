# 正交的两条轴为什么要轮流读

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [同一斜面](same-plane.md) · [按层操作](planes.html) · [二进制判据](scale-powers.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

点仍在 $x+y+z=0$ 的整数格里。选两条方向

$$
e=(1,-1,0),\qquad f=(1,1,-2).
$$

点积为零。平方长分别为二和六。沿它们写 $P(a,b)=ae+bf$，取代坐标差后，

$$
\|P(a,b)-P(a',b')\|^2
=2\big((a-a')^2+3(b-b')^2\big).
$$

反向给定任意整点 $(x,y,z)$，直接读 $(x-y,x+y)$。不必把分母二消掉。对应的二元平方和是原距离平方的两倍。乘二不改变三的因子个数，见 [`pull`](Lean/FourteenThreeScalesPlane.lean#L58)、[`push`](Lean/FourteenThreeScalesPlane.lean#L68)、[`double`](Lean/FourteenThreeScalesPlane.lean#L42)。

## 一　为什么要换轴

记坐标差为 $r,s$，读数是 $r^2+3s^2$。若三不能整除这个数，第一轴就能区分两端的模三读数。若能整除，则 $r$ 一定被三整除，因而

$$
 \frac{r^2+3s^2}{3}=s^2+3(r/3)^2.
$$

下一次的第一轴正是原来的第二轴。逐点做 $(a,b)\mapsto(b,\lfloor a/3\rfloor)$，由于两点的 $a$ 同余，差正好按上式走。见 [`projected`](Lean/FourteenThreeScalesPlane.lean#L79)、[`drop_cost`](Lean/FourteenThreeScalesShift.lean#L41)、[`descend`](Lean/FourteenThreeScalesShift.lean#L49)。

这给了正交和次方一个可以分开验证的角色。正交去掉了交叉项。两根轴的平方长比三，使每次下移恰好交换两轴。只有正交而缺少这个比例，推不出同样的递推式。

## 二　每个允许层贡献一个三进制数字

第 $k$ 层指距离平方被 $3^k$ 整除，却不能被 $3^{k+1}$ 整除。取任意有限的允许层集合，各边可自行落在其中一层。若开放 $n$ 层，能表示的图恰为可用至多 $3^n$ 色的图，见 [`exact`](Lean/FourteenThreeScalesCapacity.lean#L33)。

从低往高逐层交换，每到一个允许层就保留当前第一轴除以三的余数。把保留的数串起来。每条合格的边至少有一位会不同，见 [`separate`](Lean/FourteenThreeScalesPack.lean#L54)。

反过来，从高往低写入一位 $i=0,1,2$。未开放的层写零。做

$$
(a,b)\longmapsto(i+3b,a).
$$

若两份输入本次写入不同数字，新的二元平方和差量模三非零。若写入相同数字，两点间的二元平方和正好变为三倍，见 [`raise_cost`](Lean/FourteenThreeScalesShift.lean#L58)、[`realize`](Lean/FourteenThreeScalesPack.lean#L77)。最后放回三维整数平面。把全部名字同时放进去，就得到需要 $3^n$ 个不同名字的完整图，见 [`sharp`](Lean/FourteenThreeScalesCapacity.lean#L45)。

## 三　只取共同长度

若所有边的平方长都精确为 $2d^2$，就只有一个共同层。从一层可读回三色。反向摆一个等边三角形即可。这说明[三色的那个结论](rational-points.md)为何能容许有理坐标。

对照[二进制读法](integer-planes.md)，同一斜面每个二进制允许层能携带四个选择。两种规则询问的可接受距离集合不同，分别得出三和四并不矛盾。此处推演讨论的是指定的算术条件，未把真实测量误差等同于取模。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
