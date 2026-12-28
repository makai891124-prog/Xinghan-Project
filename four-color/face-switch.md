# 只交换一对相邻面的符号，整张图需要付多少

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [九点变化](nine-signs.md) · [交换守恒量](switch-signs.md) · [共同绕行](switch-routes.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

[九点图](two-units.html)里，五圈读数不动，交换两张相邻面的整数和，就能从一份阻碍补中心的面和进入允许补中心的另一份。能不能把这个动作放到任意共边上？下面给出一个充要条件，再用它检查一次失败的思路。

仍在[原图归约](real-reduction.md)里的定向三角面表上，记 $W_{ij}\in\{-1,0,1\}$，反向变号，逐面有向和是 $\pm2$。选一条内边 $xy$，要求五圈有向读数不动，沿 $xy$ 读到的面减四，沿 $yx$ 读到的面加四，别的面都不动。允许所有内边重填。若成功，前一面从正变负，后一面从负变正。见 [`on_two`](Lean/FourteenSwitchChargeTwo.lean#L54)。重填后仍可[积分回真实颜色](face-cuts.md)，在五圈任意一点校准即可保持五圈原色。

## 一　先拿掉这条共边

拿掉 $xy,yx$。别的有向边 $ij$ 每走一步，付 $1-W_{ij}$。所以顺箭头免费，零边付一，逆箭头付二。允许在五个圈点之间免费转接，因为下面的高度函数在五圈上为同一个常数。**转接处不声称有一条原图边。**

**交换能成功，当且仅当 $W_{xy}=1$ 且从 $x$ 到 $y$ 没有代价零或一的绕行。** 见 [`exact`](Lean/FourteenShortDetourResult.lean#L85)。成功时最小费用恰好为二，共边在每一份新实现里都写 $-1$。允许绕行重复顶点或边。

先导出一般门槛。用 $\delta_{xy}$ 表示在 $xy$ 写一、$yx$ 写负一、其余写零的表。新边表 $U$ 有指定的逐面变化，故 $U-W+4\delta_{xy}$ 每面和都严格为零。由圆盘的整数积分，

$$
U_{ij}=W_{ij}+H_j-H_i-4\delta_{xy}(ij).
$$

五圈不动，所以 $H$ 在圈上恒定。共边以外的每一步必须有 $H_j-H_i\le 1-W_{ij}$。共边上 $U_{xy}\ge-1$ 则要求 $H_y-H_x\ge 3-W_{xy}$。所以**每条**绕行至少花 $3-W_{xy}$。见 [`lift`](Lean/FourteenFaceSwitchResult.lean#L36)、[`necessary`](Lean/FourteenFaceSwitchResult.lean#L59)。

反过来，若这一下界成立，令 $H_i$ 是从 $x$ 到 $i$ 的最小费用，在 $3-W_{xy}$ 处截断。到不了的点取截断值。沿边接一步即得所需上界，反向也用一次就得到下界。$H_y-H_x$ 恰为截断值，给出 $U_{xy}=-1$。面和改变四的整数倍且绝对值不超过三，故仍只能是正二或负二。见 [`realize`](Lean/FourteenRouteCostResult.lean#L61)、[`sufficient`](Lean/FourteenFaceSwitchBuild.lean#L90)、[`criterion`](Lean/FourteenFaceSwitchResult.lean#L85)。

## 二　为什么费用二总能做到

设沿 $xy$ 的面是正面 $xyz$。试走 $x,z,y$。这两个方向都反着走正面的边。

- 原来是零边，反向走只花一。
- 原来是正一，反向本来要花二。若是圈边，可以免费转接。若是内边，另一面必为负面，因为反向读数已经是负一。从该面另一个角绕过去，读到一条零边和一条正一边，只花一。这个角与原来的第三点不同，因此没有偷偷用回被拿掉的边。

两段合起来至多花二。见 [`half`](Lean/FourteenShortDetourHalf.lean#L76)、[`leg`](Lean/FourteenShortDetourAround.lean#L49)、[`around`](Lean/FourteenShortDetourAround.lean#L60)。若交换成功，沿 $xy$ 的面一定原本为正。于是

$$
2\ge H_y-H_x\ge 3-W_{xy}\ge 2.
$$

三处同时取等。代回公式，$W_{xy}=1,\ U_{xy}=-1$，见 [`reverse`](Lean/FourteenShortDetourResult.lean#L65)。有正一就已经保证正面，上节的一般门槛因此化成开头的充要条件。

## 三　被这个结论排掉的一条路线

最初想让[索取两单位的最小区域](port-pairs.md) $K$ 一步步严格增大。标准五圈上，沿 $K$ 向外的每条内割边都写满正一。若有办法只换两张面，同时让这条边变成零，那么新表里任何索取二的区域都不能分开这两张面。算回旧面和，仍索取二，因而包含旧 $K$，还要多含外侧那张面。这个条件推论在 [`grow`](Lean/FourteenGrowRegionGrow.lean#L86)。

若绕行都要花至少三，就能把高度差取到三，实现上面的置零步骤，见 [`advance`](Lean/FourteenGrowRegionGrow.lean#L97)。但 [`automatic`](Lean/FourteenShortDetourAround.lean#L85) 对**每一条**这样的边都给出至多二的绕行。事实上 [`reverse`](Lean/FourteenShortDetourResult.lean#L65) 已经直接排除了交换后置零。

因此这条严格增长路线没有可以启动的第一步。[`obstruction`](Lean/FourteenGrowRegionResult.lean#L80) 中极大区域的短绕行条件对任意区域的正一内边都自动成立，单凭它不能排除反例。保留这段证明，是为了指出把“可作交换”加强到“可作交换又能置零”时，具体多出了哪一格费用。

下一篇检查实际能做的交换留下什么。[同号对数](switch-signs.md)与[逐条绕行的代价](switch-routes.md)都可以同时比较所有实现。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
