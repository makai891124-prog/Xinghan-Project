# 每一页为什么都读到同样的四项

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [只让空位说话](empty-place.md) · [改用指定路径](pin-paths.md) · [任意符号](free-symbols.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

## 一　取哪一张图

这里用原图 $G$，中心也在。三角形是三个两两相邻的顶点，**包括可能包住别的顶点的三角形**。只把它叫作一页。把三点循环排列或反读，仍对应同一个空位。本篇的“面”都按这个意义使用。

要求有三角形，每条边都在至少一张三角形里，任意两张三角形能沿共边走通。Lean 把最后一条写成闭包性质。若一种性质可以随换序和共边传递，它从一张表就能传到所有表。见 [net](Lean/FourteenChambersTriangles.lean)。

一般有限平面图未必满足这些条件。沿用[既有归约](real-reduction.md)，若出现反例，能取得[同表场景](Lean/ThirteenCompletionScene.lean)。删去五邻中心的盘里，每条边都在给定的面表上，各面可沿共边传递。原图中每条辐边又与一条圈边同属三角形。原图的任意三角形至少有一条边避开中心，沿这条边便接入盘上的面表。因此整个原图具有上述性质。见 [`covered`](Lean/FourteenChambersTriangles.lean#L68)、[`meet`](Lean/FourteenChambersResult.lean#L33)、[`network`](Lean/FourteenChambersResult.lean#L55)。此后直到最后一步都不用平面性。

## 二　四项怎样走

对面 $xyz$ 写 $h_{xyz}$ 表示空位。每对第三点 $z,w$ 给出同一个直连或交叉选择 $R(z,w)$。第三点对在别处复现时不重选。Lean 容许有序输入，若两个方向相互矛盾，分离本身会失败。由连接生成的等价关系见 [joined](Lean/FourteenWiringRules.lean)。孤点、不成三角形的三元组没有参加任何一页，下文都排除。

令 $p$ 是任意取值的函数，接通的位置必须同值。记

$$
A_{xyz}=[p(x),p(y),p(z),p(h_{xyz})].
$$

换序只排列前三项。走过 $xy$ 时前两项不动，后两项或保持，或交换。连续传下去，任意两页的四项只差排列。特别是，重复项也跟着走。见 [`across`](Lean/FourteenWiringPage.lean#L39)、[`same_page`](Lean/FourteenWiringPage.lean#L47)。

给每个位置报出它能连到的全部位置，这就得到一个特定的 $p$。两个报告相等当且仅当两处接通。由此每一簇都在任一页出现，最多四簇。对任意别的标价，实际读数也至多四种。见 [`together`](Lean/FourteenWiringRules.lean#L56)、[`ceiling`](Lean/FourteenWiringPage.lean#L62)、[`bring`](Lean/FourteenReadingFactor.lean#L28)。

## 三　当起始页的四项互异

所有表的四项都互异。选一页给它们临时命名，沿用同一份命名，图的每条边就有不同的两个端点。每条共边接法也都恢复出来。直连的第三点同名，交叉时一个第三点就是另一张表的空位，所以两点一定不同。

反过来，给定合法四色，取 $R(z,w)$ 为两点颜色不同。每个空位填入三点没用的名字。若第三点同色，则缺色也相同。若第三点异色，则四点用全四色，正好交叉。着色与这个接法相容，所以不会把一页中不同的两处接通。见 [`emitted`](Lean/FourteenWiringRecord.lean#L47)、[`exact`](Lean/FourteenWiringResult.lean#L39)。

这里还可以说得更精确。只要一份标价能分开起始页四项，任何另一份相容标价都是对这四个读数逐个施加同一个函数。在同一接法下，分开的标价不会额外认同两簇，见 [`factor`](Lean/FourteenReadingFactor.lean#L44)、[`equality`](Lean/FourteenReadingFactor.lean#L57)。这也说明“同读”在哪一步才足以推出“同簇”。

## 四　若放任局部重号

假设每个空位都避开本页三个点。若有一页两个顶点同读，那么此值在每一页至少出现两次。没有任何空位能取这个值，否则它一定与本页某个点相撞。剩下两个位置最多给出两种空位读数。因此，**空位有三种或更多读数时，逐页避让已经保证四项互异**。见 [`unique`](Lean/FourteenReadingMany.lean#L35)、[`rich`](Lean/FourteenReadingMany.lean#L54)。

若一份已分离的标价只用一两种空位读数，把这两种合并。每页的三个实际点至多含它们中的一个，所以三个点仍两两不同。对面第三点若原先不同，恰好用了这两个空位值，合并以后就相同了。给空位统一添一个新名字，全部直连也能分开四项。见 [`merge`](Lean/FourteenReadingTwo.lean#L49)、[`close`](Lean/FourteenReadingTwo.lean#L68)。

这给出两个都已核验的等价目标。其一是存在一种接法保住四簇，见 [`four_iff_free`](Lean/FourteenWiringResult.lean#L56)。其二是全直连成功，或存在一种接法让空位至少分三簇且都避开本页顶点，见 [`four_iff_gaps`](Lean/FourteenReadingResult.lean#L51)。**平面性保证这种选择总能成功**这一步仍然空缺。

[从两项消去到平方和](moments.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
