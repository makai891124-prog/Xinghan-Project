# 层可以跳过，为什么容量仍恰为四的 n 次方

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [平面与格点](same-plane.md) · [手动开关各层](planes.html) · [限制在平面上](integer-planes.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

取有限集合 $S$，里面是允许的非负整数层号。记 $n=|S|$。每个顶点只放一个三维整点。每条边可以选自己的 $k\in S$，但要让平方长落在指定层，

$$
D=4^k(4b+2),\qquad b\in\mathbb Z.
$$

一条合格的边只可能属于一层，见 [`unique`](Lean/FourteenLatticeLevel.lean#L62)。Lean 用从低到高的一列布尔值表示层集合，只计其中“开”的次数，见 [`number`](Lean/FourteenScalesRead.lean#L39)。

**定理**　满足上述距离要求的摆法存在，当且仅当图可以用至多 $4^n$ 个名字着色。开放的层是否相邻无关紧要。见 [`exact`](Lean/FourteenScalesResult.lean#L48)。

## 一　从一组点读出一个名字

选定第一、第二坐标。对每个顶点在第 $k$ 层只读

$$
\left(\left\lfloor x/2^k\right\rfloor\bmod2,\
      \left\lfloor y/2^k\right\rfloor\bmod2\right).
$$

把所有开放层读到的两位按顺序拼起来。同一顶点的名字不依赖正在看哪条边。任何相邻两点在其距离所在层一定有差异，因为[丢掉一轴的判据](rational-points.md)适用。于是至多 $4^n$ 个名字足够，见 [`separate`](Lean/FourteenScalesRead.lean#L62)。

## 二　从名字造点，逐层检验干扰

反过来，每个名字写成 $n$ 个四进制数字，每个数字是一对比特 $(a,b)$。在第 $k$ 层，把向量

$$
2^k(a,b,a\oplus b)
$$

加入坐标。未开放的层一律添零。最终无论用了多少层，仍只有三个整数坐标。

两个名字不同，设最低不同层为 $k$。比它低的所有项都抵消。约去 $2^k$ 后，两点的这一层有两项奇偶不同。更高层加上的全是偶数，不会影响这个结论。所以平方长恰落在第 $k$ 层。见 [`independent`](Lean/FourteenLatticeDrop.lean#L49)、[`realize`](Lean/FourteenScalesWrite.lean#L59)。而且这个造法放回第一节，逐位读出原名，见 [`inverse`](Lean/FourteenScalesWrite.lean#L43)。

这个方向很关键。若只有第一节，$4^n$ 还可能只是过宽的上界。现在取全部 $4^n$ 个名字各自造点，任何两点间都能连边。相应完整图需要同样多的不同名字，见 [`sharp`](Lean/FourteenScalesResult.lean#L70)。

## 三　一个不连续的例子

只开第零和第二层。每个坐标都把两份读数分别放在权重 $1,4$ 处，第一层空着。最低不同层为零时，平方长除四余二。最低不同层为二时，平方长先除十六，再除四余二。一共恰为十六个名字。可在[互动页](planes.html)下方的“斜面 · 二进制”里复查，那里第三坐标取前两个数字之和的相反数，仍有相同容量。

如果一个层也不开，只有无边图可以摆放，空串恰好是唯一的名字。允许的尺度增加，乘方随独立层数增长。这里的 $n$ 一直在数哪些差异可以保留，环境依然是三维。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
