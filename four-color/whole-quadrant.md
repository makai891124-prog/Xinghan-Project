# 两块闭区域要共用多少坐标

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [双控制](dual-control.md) · [三块区域的实验](three-regions.html) · [换到边旁的小片](twelve-frames.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

“各个平面图形一直被分配在同一个象限中”有一个容易漏掉的自由度。一次只看一块，还是考察一条边时要让两块在同一个标架里同时被看见？这里把两种操作都保留下来。

## 各有各的原点簇

给一张有界地图的每块区域指定一个固定标签，每块每一刻都可以自己挑原点。即使另有人规定转动方向，[逐方向的投影界](dual-control.md)仍然保证这些标签可以实现。甚至全图都用 $++$ 也能做到。故这个自由度能稳定区域的符号。共边为什么要异号，要看两簇之间怎样交互。

## 原点一定要落在边上吗

若原点落在一条直边的相对内部，向两头各取一点。以原点为基准，两向量的正系数组合等于零。若它们同时在同一个闭象限，逐坐标看同号的两项相加为零，每项都得是零。于是两点都和原点重合，矛盾。正交旋转保留这条关系。整数坐标与正整数权重的证明见 [`both_zero`](Lean/FourteenBoundaryOriginResult.lean#L17)、[`axis`](Lean/FourteenBoundaryOriginResult.lean#L31)、[`excluded`](Lean/FourteenBoundaryOriginResult.lean#L46)。

这只排除**整条边都留下**并且**原点在该边内部**的那一步。端点或延长线需要另看。对只要求区域内部进象限的多边形，取极限，闭包也须在对应闭象限内。

## 允许每条共边自己决定会面的时间、原点和转角

试一个较强的规则。各区有永久标签，相邻两区标签相异。对每一对相邻区域只要求存在一次会面，在这一次里两区整块分别进入自己的闭象限。其它区域可以不参加。没要求三块同时见面，也不限制两次会面相隔多远。标架的坐标映射只需要能区分不同的点。

共边上能取两个不同的点。若两标签的两个符号都相反，两个闭象限只在原点相交，共边的两点被迫都在原点，矛盾。见 [`center`](Lean/FourteenFixedQuadrantShared.lean#L48)、[`no_diagonal`](Lean/FourteenFixedQuadrantShared.lean#L54)。

因此每次会面必须恰好改变一个符号。把四个符号对分成两组

$$
\{++,--\}\qquad\text{和}\qquad\{+-,-+\}.
$$

每过一条共边必定换组。沿奇数条边回到原区，就要求同一区同时在两组里。图上只需三块两两共边就能检出矛盾，哪怕每条边都用独立的时刻与转角。见 [`binary`](Lean/FourteenFixedQuadrantShared.lean#L68)、[`triangle`](Lean/FourteenFixedQuadrantShared.lean#L75)、[`time_triangle`](Lean/FourteenFixedQuadrantResult.lean#L56)。[自己试选三个标签](three-regions.html)。

若每条有向共边本来都能把两块放到 $++$ 与 $-+$，二分条件也足够，见 [`exact_two`](Lean/FourteenFixedQuadrantResult.lean#L38)。将这个额外的几何前提写出来很重要。形状弯曲或互相包围时，相邻两区未必可以用一条直线隔开。

## 哪一步可以放开

这个矛盾依赖“**同一次会面、同一个原点、两块闭区域的全部点**”。它没有排除各用各的原点簇，也没有排除从不同时间的相同点读出交互。

下一步[只读共边两侧各一小片](twelve-frames.md)，把它们在不同边上的区域归属保留，再问同一块区域的许多读数能否拼在一起。这里明确换了一条观测规则。它让原点仍然能选在边上。

[哪些角度可用](common-frame.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
