# 分别能分开，能否同时分开

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [从闪烁的点谈起](valuation-atlas.md) · [公共边](shared-edge.md) · [两侧互动](paired-rim.html) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

在最初的对谈里，我们担心一件事。一个生活在线上的人先后读到两次“亮”，凭什么把两个亮点认作同一处？换到四色问题里，反过来问也很要紧。

在一张图上，我能把零号点和一号点读成不同。再换一把尺，也能把零号点和二号点读成不同。这样继续下去，直到把零号点和其他四点都分别分开。我能否只用**同一把尺**，让零号点独自亮起来？

这个要求在一般的代数系统里会落空。例如只许三位报告满足 $x\oplus y\oplus z=0$。任意两个位置都可以分开，三处分别读 $1,0,0$ 却做不到。不能只凭“我们把它们分成几簇了”就宣布这些簇可以彼此独立地变化。

## 一　可以在什么范围内做到

固定本项目的归约盘。选任意一批面 $T$，把面边出现两次的地方消去，得到偶度边集 $D$。每个点填一位。沿 $D$ 的边，从任何一点出去，通向一的边数都必须为偶数。全部允许的报告构成 $K_D$。

在外环五处定义关系

$$
i\sim_T j\quad\Longleftrightarrow\quad
\forall p\in K_D,\quad p(y_i)=p(y_j).
$$

**边界上一份指定的报告能接到整个核中，当且仅当它在每簇内同值。** 这在同一张图的每一个子表 $T$ 上成立。见 [`faces`](Lean/FourteenOuterKernelResult.lean#L94)。所以若零号点和其余四点都能分别分开，它就是单独一簇，确实能只点亮它。见 [`available`](Lean/FourteenSingleSeatSeat.lean#L96)。

这个结论现在只涉及一位读数和给定的核。若换成要求原图上已经合法的四个名字，问题仍然开放。每个核只是带符号和中的一个局部项。

## 二　独立性如何从平面结构中来

先用[角上的标签](corner-labels.md)。把全核的每一份报告都当作一把尺，每个角同时保留所有尺的读数。外边界一个位置的完整标签就是该点在全核中的整列读数。因此两个边界标签相同恰好表示它们同簇，见 [`same`](Lean/FourteenOuterKernelExtend.lean#L73)。

现在把任意二值函数 $g$ 作用到这些完整的标签上。它可以极不线性。例如只在一个指定标签上取一，其他全取零。这一步通常会破坏原来的线性关系。这里有办法把它接回来。

1. 只先读角标签的差 $W_g(xy)=g(a)-g(b)$。过边时两端保留或交换，所以反向后模二相容。每个三角形上的差相加为零。在盘上积分，得到一份顶点报告 $q$，使 $W_g(xy)\equiv q_x+q_y\pmod2$。
2. 对任意顶点试探量 $t$，已有整数恒等式 $\sum_{xy\in D}W_g(xy)(t_x+t_y)=0$。代入 $q$，每个顶点自己乘自己的项被偶度消掉，留下的正是邻接核条件。故 $q\in K_D$。见 [`recover`](Lean/FourteenOuterKernelRecover.lean#L68)、[`integrate`](Lean/FourteenOuterKernelRecover.lean#L90)。
3. 在外边界，积分得到的读数与指定结果逐边有相同的差。沿五环传递，两者只差一个共同的位。全体一起翻动仍在核中，校准这一位就全部对齐。见 [`offset`](Lean/FourteenOuterKernelBoundary.lean#L82)、[`boundary`](Lean/FourteenOuterKernelBoundary.lean#L88)。
4. 凡在簇内同值的指定报告都能写成上面某个 $g$ 的结果。其余没遇到的标签可先取零。见 [`on_labels`](Lean/FourteenOuterKernelExtend.lean#L76)、[`extend`](Lean/FourteenOuterKernelExtend.lean#L87)。最后把报告限制到有限支撑，并消去原表的双重边。

直接在**顶点**上做任意非线性换元没有这样的保证。这里先把同一顶点在不同面上的角分开、按过边规则接合，再用积分回到一份顶点读数。解耦和接合分别有自己的依据。

## 三　下一步读什么

打开[一张盘的两种读法](paired-rim.html)，选相邻两面，点左侧的一号位置。右侧零号、二号始终要一起变化。原因见[互补两侧的成对约束](paired-terms.md)。要知道每个位置保留多少内部实现，见[按簇计重](whole-cluster.md)。严格性目前停在[中间层的阈值](middle-mass.md)。

[只沿角追踪的判据](angle-paths.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
