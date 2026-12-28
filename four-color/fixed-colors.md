# 一个顶点还能不能改变颜色

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [两条共同的迹](common-routes.md) · [面和的由来](face-cuts.md) · [原先的一位观测](binary-field.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

给定一份删点着色。把四个颜色固定地编号为模四余数，算出有向边值 $W_{xy}=((p_y-p_x)\bmod4)-2$。只在读数为 $+1$ 的方向画箭头。零边没有箭头。在下面所有比较中，圈上的五个颜色不许改变，每张面上三个有向边值的**整数和**也不许改变。

**恰好以下顶点不能改变颜色**。从五圈某点可以沿箭头走到它，并且从它可以沿箭头走回五圈某点。两个圈点可以不同，路长允许零。见 [`exact`](Lean/FourteenHeightsResult.lean#L94)。

若缺少任一方向，构造出的另一份实现会使此点改变一格。这个判据允许在有诸多内部实现时，只用其中任意一份就读出全部固定点。

## 一　为什么可以从模四走到整数

设另外一份相容的真实边表为 $U$。面和相同意味着差 $U-W$ 绕每张面都严格为零。由圆盘上的整数积分，存在 $H$ 使

$$
U_{xy}-W_{xy}=H_y-H_x.
$$

五圈原色相同，所以 $H$ 在五圈为同一个常数。去掉它，把圈上的高度都定成零。又因 $U_{xy}\le 1$，可得

$$
H_y-H_x\le1-W_{xy}
$$

对每个有向边成立。反向也写一次就有下界。见 [`integrate`](Lean/FourteenHeightsLift.lean#L59) 和 [`adjust`](Lean/FourteenHeightsLift.lean#L85)。

反过来，满足这一组不等式且在圈上为零的任一整数 $H$ 都给出一份重填。用 $p_x+H_x$ 模四读颜色，逐条边都会读到 $W_{xy}+H_y-H_x$。这是因为该数在 $[-1,1]$ 中，移回去加二后恰好在合法余数 $1,2,3$ 之内。每张面的高度差望远镜相消。见 [`patch`](Lean/FourteenHeightsMove.lean#L46)、[`legal`](Lean/FourteenHeightsMove.lean#L95)。

这里还有一种可以直接做的耦合。两份合法高度逐点取较大者，或者逐点取较小者，仍满足同一组不等式。见 [`extremes`](Lean/FourteenHeightsMove.lean#L101)。这个操作用的是已经对齐到同一份原边表的整数高度，不能直接对颜色编号取大小。

## 二　两种方向缺失，各给出一次整簇翻动

沿箭头 $x\to y$，上界为零，故 $H_y\le H_x$。从五圈走到一点，限制了它的上界。能再走回五圈，限制了下界。两向同时成立，高度只能是零。沿路径积分可以把这个结论转回颜色余数。见 [`transport`](Lean/FourteenHeightsArrow.lean#L66)、[`locked`](Lean/FourteenHeightsArrow.lean#L77)。

若没有圈点能走到 $x$，把所有沿箭头能到达 $x$ 的点一起升高一格。它们不碰五圈，且没有箭头从外部进入。这就保证了零上界的边不会受损。其余边的上界至少为一。见 [`move_up`](Lean/FourteenHeightsResult.lean#L55)。

若从 $x$ 走不到任何圈点，把从 $x$ 能到达的点一起降低一格。同理没有箭头从这批点走出。见 [`move_down`](Lean/FourteenHeightsResult.lean#L74)。

这里的“簇”是相对箭头可达性选出的点集。它可以切穿先前按颜色某一位归并的簇。分辨两种操作各自保持哪些数据，才有理由把两种聚合过程放在同一张图里。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
