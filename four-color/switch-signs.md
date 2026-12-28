# 只看两侧同号的内边，交换留下什么

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [交换判据](face-switch.md) · [共同绕行](switch-routes.md) · [奇度流](odd-flow.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

把整数和 $+2,-2$ 分别简记为正面、负面。每条内边看两侧的面，若同号就给这条边作标记。现在允许任意多次操作，每一步可以任选其一。

1. 保持逐面整数和，在全图重新填边。这一步连五圈读数也允许改变。
2. 保持五圈读数，按[上篇](face-switch.md)交换一对相邻面的正负，允许全体内边同时重填。

始终保持三件事。**每条五圈边贴着的那张面的符号不动。正正相邻的对数不变。负负相邻的对数也不变。** 计数以原面表的内边为单位，每条只计一次。标记可以移动。见 [`invariant`](Lean/FourteenJointMarkChain.lean#L89)。形式化把第一种关系放得更宽，连不作合法边表使用的中间记录，只要各张面和相同，也不影响这三个结论。

## 一　为什么要看两侧同号

一张正面有两条正一边、一条零边。负面对称。两侧共用一条非零边时，读数必相反，因此面号也必相反。于是标记只能在零边上，每张面至多碰一条标记。见 [`entry`](Lean/FourteenRimLockZero.lean#L51)、[`saturated`](Lean/FourteenSignCountSpin.lean#L87)。

这与[奇度流](odd-flow.md)给出了同一组边。给定着色 $g=(\mu,p)$，本段用编号 $\mu+2p$。内边 $xy$ 两侧的第三点分别是 $z,w$。有

$$
\text{两面同号}
\ \Longleftrightarrow\
\mu_x=\mu_y\ \text{且}\ g_z\ne g_w
\ \Longleftrightarrow\
J_{xy}\ne 0 .
$$

确实，零边的两端在模四圆周上相对，两个第三点各只有另两个余数可用。两面绕共边的方向相反，第三点也相异时，面和才相同。见 [`thirds`](Lean/FourteenJointMarkCurrent.lean#L55)、[`same`](Lean/FourteenJointMarkCurrent.lean#L85)。这里的 $J$ 沿用奇度流那一篇的位次。若使用[标准圈边编号](port-pairs.md) $A,B,C,D=0,2,3,1$，要先把颜色改读成这个编号的低位和高位，不能沿用改名前的两位。

## 二　一张变号的面上，谁一定要动

共边必须从正一变成负一，见 [`reverse`](Lean/FourteenShortDetourResult.lean#L65)。看任一张变号面，再取它的一条非共边。

- 若该边是内边，另一张邻面保持原号。两边都非零会强迫变号面的符号也保持，矛盾。
- 若该边是圈边，读数固定，非零就不允许面变号。

所以它在交换前后至少有一次读零，见 [`one_zero`](Lean/FourteenRimLockZero.lean#L83)。每张面每次都只有一条零边，共边从不为零。两条非共边因此必须**各读零恰好一次**。两条都要动，这立刻排除了圈边，见 [`unequal`](Lean/FourteenRimLockResult.lean#L51)、[`rim`](Lean/FourteenRimLockResult.lean#L77)。

## 三　沿旧零边退出，沿新零边进入

两条非共边的另一侧各自保持原号。当一条边非零时，两面异号。另一时刻仅一侧变号，就必同号。所以每一张变号面都撤去一个同号邻接，再得到一个同号邻接。交换的两面共边始终无标记。原来的一正一负各撤去一对，后来的一负一正各补入一对。

这一步需要考虑重复计数。令 $w$ 是任意从面和到整数的函数。每对同号面记权 $w(Q)$。把一条边的总权变化只分给它变号的那一侧。共边两侧都改号，但一直没有权重。两侧均不改号的边也没有变化。见 [`assign`](Lean/FourteenSignCountAssign.lean#L74)、[`edge_balance`](Lean/FourteenSignCountAssign.lean#L99)。

现在绕一张面读三次。这张面分到的变化恰是 $w(Q')-w(Q)$，见 [`face_change`](Lean/FourteenSignCountSum.lean#L71)。利用

$$
4\bigl(w(Q')-w(Q)\bigr)=
\bigl(w(2)-w(-2)\bigr)(Q'-Q)
$$

逐面相加。内边反向抵消，五圈不动，总和为零，见 [`sum_change`](Lean/FourteenSignCountSum.lean#L92)、[`both`](Lean/FourteenSignCountResult.lean#L66)。分别让 $w$ 为正面和负面的指示函数，便得到两项独立的计数等式。这里说分别守恒，没有声称它们在所有图上代数独立。

在[九点例子](nine-signs.md)的甲到乙，$UW, TW$ 上的标记分别移去，$UV,TV$ 上补入。$US$ 上的负负邻接不动。因而这两个计数相同的状态，可以有完全不同的中心延拓能力。守恒只限制可走的步骤，不能直接判断能否补中心。

[不局限于一对面时可以怎样齐改](trim-marks.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
