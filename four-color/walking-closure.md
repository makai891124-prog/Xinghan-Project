# 沿边走一圈，位置回来了，符号也回来吗

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [标架的乘积](frame-product.md) · [三角面上的选择](triangle-origin.md) · [几何积分](origin-integral.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

把四个符号按逆时针次序记成 $++,-+,--,+-$，依次编号 $0,1,2,3$。一个符号读数加一表示向下一个符号转动。这里只给**符号**编号，实际坐标轴转动的角度见[十二架坐标](twelve-frames.md)。

每条有向边只留一个位置 $P(x,y)$。左移、居中、右移对应的整数增量为 $-1,2,1$，记成 $h(x,y)$。沿边从一个已知符号 $a$ 出发，另一侧的符号就是

$$
a+h(x,y)\pmod 4.
$$

三个增量都非零，所以在一次扩展中一定得到异号。逆向沿同一条边走，左移和右移应当交换，居中仍为居中。见 [`angle`](Lean/FourteenOriginTurnSum.lean#L43)、[`back_step`](Lean/FourteenOriginWalkTrace.lean#L57)、[`reverse`](Lean/FourteenLocalPositionFace.lean#L54)。

## 随机选一条路能告诉我们什么

允许沿已有的边任意游走，可以折返、复用和交叠。另允许在不同的试验之间跳到任何起点。相邻两次测量若没有经过图上的边，中间没有指定增量，不能给它虚构一条边。

给定一次位置选择 $P$，以下三件事等价。

1. 每条闭合游走的整数和都被四整除。
2. 从同一点同一符号出发，沿任意两条路到同一个终点都给出同一读数。
3. 存在整数函数 $w$，对每条有向边有 $h(x,y)\equiv w(y)-w(x)\pmod4$。

走过的每一步都能在符号和整数之间互译，见 [`add_up`](Lean/FourteenOriginTurnSum.lean#L66)、[`lift`](Lean/FourteenOriginTurnSum.lean#L54)、[`zero_iff`](Lean/FourteenOriginTurnSum.lean#L78)。先沿一条路倒走再沿另一条路正走，给出路径无关，见 [`backwards`](Lean/FourteenOriginWalkTrace.lean#L65)、[`iff_independent`](Lean/FourteenOriginWalkTrace.lean#L77)。沿闭路相加时势差抵消，反向构造势函数见 [`iff_primitive`](Lean/FourteenOriginTurnIntegral.lean#L67)。

## 先任选抵达各点的路，只做逐边检查

每个连通分量挑一个共同起点。Lean 通过相邻点的可达起点集合相同来实现，见 [`identical`](Lean/FourteenOriginWalkSelect.lean#L33)、[`same_start`](Lean/FourteenOriginWalkSelect.lean#L42)。在每个点 $x$，任取一条从该起点抵达的路，累计增量记作 $w(x)$。这时尚未假定闭路相容。见 [`select`](Lean/FourteenSelectedWalkResult.lean#L47)。

假设边的正反位置已经配好。检查一条边 $xy$ 时沿选定的路走到 $x$，经过 $xy$，再沿 $y$ 的选定路线倒回。该闭路的读数模四等于

$$
w(x)+h(x,y)-w(y).
$$

每条边查这一个量，全部通过就保证所有闭合游走都通过。见 [`check_at`](Lean/FourteenSelectedWalkResult.lean#L54)、[`one_per_edge`](Lean/FourteenSelectedWalkResult.lean#L63)。挑路可以任意，成功由逐边检验决定。若有一次失败，就已有一条实际闭路见证矛盾。

## 从时间还原区域

从共同起点带着 $--$ 出发，用任意一条抵达路线赋给区域唯一的符号。各边异号，原来的位置也全部被恢复，见 [`restore`](Lean/FourteenOriginWalkSelect.lean#L68)、[`same_positions`](Lean/FourteenOriginWalkResult.lean#L52)。把同一连通分量的起始读数整体转一个角度，不改变任何位置，见 [`turn`](Lean/FourteenOriginWalkResult.lean#L25)。

因此，一张图有四种以内的合法符号分配，恰好等价于存在一组位置使所有闭路增量为四的倍数，见 [`iff_flat`](Lean/FourteenOriginTurnSum.lean#L92)。这个闭合条件可以检验任何一组提出的原点。下一个问题是[只看实际三角面怎样检验、又怎样寻找这组原点](triangle-origin.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
