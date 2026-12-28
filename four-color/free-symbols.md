# 拿掉起始名字，只谈哪些面一起开口

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [只让空位说话](empty-place.md) · [带校准的版本](pin-paths.md) · [奇数步](odd-fans.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

这次连自然数都拿走。允许每张三角形往任意集合 $L$ 里报一个名字 $F$。面本身换了起读次序不影响读数。问题是，能否找到一份合法着色，使**任意两张面**读到相同名字，当且仅当它们在着色里缺少同一种颜色？这里不只比较相邻面。见 [represents](Lean/FourteenVacancySufficient.lean)。

## 一　先建簇，后命名

两个共边三角形读数相同，就在它们的两个第三点之间连等值线。贯通的实际点构成一簇。若两面读数不同，第一面把自己的名字指定给第二面的第三点，第二面也向第一面这样指定。指定对整簇有效。这次没有初始指定。

只做三项检查。

1. 同一簇收到的指定都相同。
2. 一张面上的顶点所在的簇，不能收到这张面自己的名字。
3. 能找到一张面，其中尚未收到指定的顶点没有两个落在同一簇。

第三项允许没有自由点。三项合在一起是充要条件，见 [`exact`](Lean/FourteenVacancyResult.lean#L27)。

## 二　第一项已经给了多少

给有指定的簇沿用指定值，给还没收到指定的簇临时用整簇当名字。把这两类名字分开存，避免字面巧合。当相邻两面报告不同，两个第三点被指定为不同值。相同时，两点本来就在同一簇。见 [`parallel`](Lean/FourteenVacancyTag.lean#L50)、[`switch`](Lean/FourteenVacancyTag.lean#L59)。

这样得到的四项表，即使含有重复，已经能用[排列守恒](four-slots.md)。因此**第一项单独保证，面上实际出现的名字最多只有四种**。这里连第二项都没有用，见 [`cap`](Lean/FourteenVacancySufficient.lean#L60)。

- 若实有四种名字，四个位置全被占满，自动互异。第一项已足够。见 [`exact`](Lean/FourteenFourReportsEnough.lean#L64)。
- 若实有至少三种，再加第二项就够。任一重号会占两处，第二项又不让这个重号做空位，余下至多两种，矛盾。见 [`broad`](Lean/FourteenVacancyResult.lean#L34)。
- 一般情况下，若两个相邻顶点重号，重复的值不可能来自某份实际指定，因为每个指定都来自一张面的报告。只能是两个未获指定的顶点共用一簇。第三项在一张表上排除这种现象，就在所有表上排除了它。见 [`forced`](Lean/FourteenVacancyField.lean#L53)、[`sufficient`](Lean/FourteenVacancySufficient.lean#L34)。

这些论证用的是重数和一一对应，没有在 $L$ 上选大小、次序或距离。得到四项互异以后，再统一命名，任意两张面之间原有的相等关系全部保留，见 [`recover`](Lean/FourteenVacancySufficient.lean#L50)。

## 三　有两个限制很容易被忽略

第一，第三项不能一概省。五角轮上所有面用同一个名字时没有任何指定，前两项都通过。所有外点却在一簇，任一页都有两个外点。第三项失败。

第二，四种面名也不能无条件要求。只有一张三角形的图已经能着色，它只有一个空位。若有[两个相邻奇扇心](odd-fans.md)，情况会改变。来自实际着色的四个名字全都会在面上出现。

## 四　问题留在哪里

反向从合法着色出发，每条等值线都传真实同色，每份指定都取自真实缺色。因此三个检查都成立，见 [`required`](Lean/FourteenVacancyRequired.lean#L64)。一般命题等价于能给每张所需平面图找到某个字母表和通过三项检查的报告，见 [`four_iff_reports`](Lean/FourteenVacancyResult.lean#L59)。

这把最初说的“等价”分成了两步。等值线传的是点的身份约束，面与面之间的同名是观察报告。直到两类信息彼此能够还原，才把它们说成刻画同一份结构。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
