# 从一次补边到完整邻圈

[目录](README.md) · [四点分隔](SQUARE-SEAM.md) · [五度点的邻居](LIGHT-RINGS.md)

## 记得哪一条边是真的

这里最小反例的精确定义是 [CriticalNet](MinimalNet.lean)。它有一个有限的顶点名集合 S，边两端的名字都在里面，图有平面表示，用四个颜色无法着色。但凡只用 S 的真子集作顶点名的简单平面图都能四色着色。这些图不要求是原图的子图，所以收缩后也能用最小性。若存在反例，[descend_net](MinimalNet.lean) 就能给出这样的反例。

在这个 S 上继续加平面图允许的边，直到边数最大。加边不可能把原来的着色失败变成成功。有限性保证能取到最大值。我们只需研究这种 [MaximalNet](RimProbeMaximal.lean)，没有把「每个最小反例本来就是三角剖分」作为假设。

[Drawing](Drawing.lean) 允许一张图借用一份比自身复杂的表示。因此还要单独把表示缩到半边数最少。每条无向边有两个朝向，半边就是指定起点的一种朝向。在最简表示中，[all_live 和 no_parallel](Bypass.lean) 保证每个朝向都代表实际边，同一有序端点对只出现一次。

## 沿一个角增加一条边

用三个置换记录半边的走法。这里沿用组合地图的**对偶**记法。edge 反转朝向，face 沿原图的同一个顶点转到下一条半边，node 沿原图一个面的边界走。它们必须满足 node(face(edge(d))) = d。

取 d 前后相邻的一个角，在两条边的另外两个端点之间补边。把这个角截成一个三角形，相当于加入两个新半边。用 [cornerMap](RimProbeCornerMap.lean) 明写三个新置换并核对上面的恒等式。核验分为四个问题。

1. 顶点是否保持？[corner_region](RimProbeCornerFace.lean) 把新增位置投回原半边，证明两位置同属一个 face 轨道当且仅当原顶点名相同。
2. 连通性如何变化？[corner_reach](RimProbeCornerParts.lean) 把旧地图中的每一步提升到新地图，新半边也能走到旧半边。分量数不会增加。
3. 新增了几个面？[corner_triangle](RimProbeCornerCount.lean) 隔离出三角形的三个位置。把它投回原来的 node 轨道后，有两条新轨道投到同一旧轨道。用 [parts_more](RimProbePartCounts.lean) 得到面数至少多一。
4. 平面性还在吗？半边数增加二，edge 轨道至少多一，node 轨道至少多一，face 轨道不会减少。代回组合地图的欧拉公式就得到 [corner_planar](RimProbeCornerCount.lean)。[add_corner](RimProbeAddEdge.lean) 再确认所需的新边确实在表示里。

所以，若原图边数已经最大，沿一个角想补的边必定已经存在。这个局部结论是 [MaximalNet.consecutive](RimProbeMaximal.lean)。

## 回返的含义

从点 x 出发的一条半边开始，反复走 face。第一次回到原位前不能有重复，否则可以消去两条行程共有的开头，得到更早的回返。再长的行程也能去掉完整圈数。这是 [first_lap、Lap.distinct、Lap.wrap](RimProbeDartRing.lean)。每个位置对应一个邻点，最简表示排除了同一邻点重复出现。因此 [drawing_fan](RimProbeFullFan.lean) 与 [MaximalNet.fan](RimProbeEveryRim.lean) 产生一圈互异的真实邻点，恰好覆盖全部邻点，前后相邻，首尾也相邻。

两条有用的推论如下。

- 一条边两端**恰好有两个共同邻点**。沿端点左右转一格给出两个不同的点，只有两个半边的短圈会违反最小度数。上界来自 [contact_bound](CountContacts.lean)。见 [MaximalNet.common](RimProbeTriangleCount.lean)。
- 一个简单四边形**至少有一条对角线**。取点 x 的邻圈。若圈外的 y 同时接触圈上不相邻的两点 a、c，那么 x、a、y、c 围成四边形。删去这四点，两段圆弧中各取一点。若还能相通，就和 a 到 y 到 c 的两步路交替却不相交，违反 [路径分离](APEX-DISK.md)。若不能相通，违反 [四点分隔](SQUARE-SEAM.md)。见 [ApexRim.bypass](RimProbeBridgeArc.lean)、[ApexRim.shortcut](RimProbeSkip.lean) 和 [MaximalNet.square_diagonal](RimProbeEveryRim.lean)。

这些是组合平面图上的结论。没有用三维多面体的实现定理，也没有调用已有的四色定理。
